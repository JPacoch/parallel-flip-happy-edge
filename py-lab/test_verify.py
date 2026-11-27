"""Self-test suite for verify_independent.py: exact geometry, triangulation checks,
parallel flip checks (including F = empty no-op), bitmask vs direct equivalence,
BFS vs PySAT cross-verification on convex and non-convex point sets, and CLI modes."""

from __future__ import annotations

import json
import random
from pathlib import Path

import pytest

from verify_independent import (
    CADICAL_SOLVER_NAME,
    GeometryContext,
    bfs_parallel_distance,
    canon_edge,
    check_general_position,
    cmd_check_batch,
    cmd_verify_witness,
    exact_parallel_distance_sat,
    is_empty_convex_quad_direct,
    orient2d,
    segments_properly_cross,
    solve_sat_depth,
)


def random_triangulation(ctx: GeometryContext, rng: random.Random) -> frozenset[tuple[int, int]]:
    """Build a valid random triangulation via greedy maximal non-crossing edge insertion."""
    edges = list(ctx.all_edges)
    rng.shuffle(edges)
    chosen: list[tuple[int, int]] = list(ctx.hull_edges)
    chosen_set = set(chosen)
    for e in edges:
        if e in chosen_set:
            continue
        if all(not segments_properly_cross(ctx.points, e, ce) for ce in chosen):
            chosen.append(e)
            chosen_set.add(e)
            if len(chosen) == ctx.expected_edge_count:
                break
    tri = frozenset(chosen)
    ok, msg, _ = ctx.validate_triangulation(tri)
    assert ok, f"Generated invalid triangulation: {msg}"
    return tri


def random_general_position_points(
    n: int, rng: random.Random, coord_bound: int = 100
) -> list[tuple[int, int]]:
    while True:
        pts: list[tuple[int, int]] = []
        seen: set[tuple[int, int]] = set()
        while len(pts) < n:
            p = (rng.randint(-coord_bound, coord_bound), rng.randint(-coord_bound, coord_bound))
            if p in seen:
                continue
            ok = True
            for i in range(len(pts)):
                for j in range(i + 1, len(pts)):
                    if orient2d(pts[i], pts[j], p) == 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                pts.append(p)
                seen.add(p)
        ok_gp, _ = check_general_position(pts)
        if ok_gp:
            return pts


def test_exact_large_integer_orient2d() -> None:
    # Values exceeding IEEE-754 float64 53-bit precision
    big = 10**20
    a = (0, 0)
    b = (big, big)
    c = (big + 1, big + 2)
    # (big)*(big+2) - (big)*(big+1) = big > 0; float64 would collapse this to 0!
    assert orient2d(a, b, c) == big
    assert orient2d(a, c, b) == -big


def test_general_position_and_bad_triangulations() -> None:
    collinear = [(0, 0), (1, 1), (2, 2), (0, 3)]
    ok, _ = check_general_position(collinear)
    assert not ok

    # Square with crossing diagonals
    square = [(0, 0), (4, 0), (4, 4), (0, 4)]
    ctx = GeometryContext(square)
    # 5 edges = 3*4 - 3 - 4, valid triangulation has 1 diagonal
    t_valid = frozenset({(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)})
    ok, msg, _ = ctx.validate_triangulation(t_valid, direct_check=True)
    assert ok, msg

    # Wrong edge count
    ok, _, _ = ctx.validate_triangulation(t_valid - {(0, 2)})
    assert not ok

    # Crossing diagonals (drop hull edge, add second diagonal)
    t_cross = (t_valid - {(0, 1)}) | {(1, 3)}
    ok, _, _ = ctx.validate_triangulation(t_cross)
    assert not ok


def test_empty_quad_bitmask_matches_direct() -> None:
    # Non-convex 6-point set (outer triangle + inner triangle)
    pts = [(0, 0), (20, 0), (10, 20), (8, 5), (12, 6), (10, 11)]
    ctx = GeometryContext(pts)

    direct_flips = set()
    n = len(pts)
    for u in range(n):
        for v in range(u + 1, n):
            for u2 in range(n):
                if u2 in (u, v):
                    continue
                for v2 in range(u2 + 1, n):
                    if v2 in (u, v):
                        continue
                    ok, _ = is_empty_convex_quad_direct(pts, u, v, u2, v2)
                    if ok:
                        direct_flips.add(((u, v), (u2, v2)))

    bitmask_flips = {(fl.old_edge, fl.new_edge) for fl in ctx.flips}
    assert bitmask_flips == direct_flips


def test_noop_and_parallel_conflict_detection() -> None:
    # Regular-ish convex pentagon (0,1,2,3,4)
    pts = [(0, 0), (10, 1), (13, 9), (5, 14), (-2, 8)]
    ctx = GeometryContext(pts)
    # Fan from 0: diagonals (0,2), (0,3)
    t0 = frozenset({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2), (0, 3)})
    # Flip (0,2)->(1,3) AND (0,3)->(2,4) simultaneously is INVALID because both share triangle (0,2,3)!
    t_bad = frozenset({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (1, 3), (2, 4)})
    # Wait: (1,3) and (2,4) even cross! Check a non-crossing simultaneous pair sharing a triangle:
    # In a hexagon, flipping two diagonals of the same triangle -> e.g. 6-gon central triangle (0,2,4)
    hex_pts = [(0, 0), (10, -2), (20, 1), (22, 11), (11, 18), (-1, 10)]
    hctx = GeometryContext(hex_pts)
    hull = hctx.hull_edges
    # Central triangle (0, 2, 4): edges (0,2), (2,4), (0,4).
    t_hex = hull | {(0, 2), (2, 4), (0, 4)}
    # Flipping (0,2)->(1,4) and (2,4)->(0,3) share triangle (0,2,4) AND cross,
    # Wait: flipping (0,2)->(1,4) yields non-crossing (1,4),(2,4),(0,4) -> valid single flip.
    t_one = hull | {(1, 4), (2, 4), (0, 4)}
    ok, msg, flips = hctx.verify_parallel_flip(t_hex, t_one, direct_check=True)
    assert ok, msg
    assert flips == [((0, 2), (1, 4))]

    # No-op step F = empty must be valid!
    ok, msg, flips = hctx.verify_parallel_flip(t_hex, t_hex, direct_check=True)
    assert ok, msg
    assert flips == []

    # SAT_free with padding via F = empty: t_hex -> t_one has distance 1, so ell=2 must ALSO be SAT!
    res1 = solve_sat_depth(hctx, t_hex, t_one, ell=1, preserve_happy=False, direct_check=True)
    assert res1.sat
    res2 = solve_sat_depth(hctx, t_hex, t_one, ell=2, preserve_happy=False, direct_check=True)
    assert res2.sat
    # And t_hex -> t_hex must be SAT at ell=0 and ell=1 (no-op)
    assert solve_sat_depth(hctx, t_hex, t_hex, ell=0, preserve_happy=False).sat
    assert solve_sat_depth(hctx, t_hex, t_hex, ell=1, preserve_happy=False).sat

    # Pentagon fan from 0 -> fan from 2 requires 2 rounds (cannot flip both (0,2) and (0,3) in 1 round)
    t_fan2 = frozenset({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (2, 4), (0, 2)})
    assert bfs_parallel_distance(ctx, t0, t_fan2) == 1
    t_fan1 = frozenset({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (1, 3), (1, 4)})
    ok_conflict, msg_conflict, _ = ctx.verify_parallel_flip(t0, t_fan1, direct_check=True)
    assert not ok_conflict
    assert "shares a triangle" in msg_conflict
    assert bfs_parallel_distance(ctx, t0, t_fan1) == 2
    assert not solve_sat_depth(ctx, t0, t_fan1, ell=1, preserve_happy=False).sat
    assert solve_sat_depth(ctx, t0, t_fan1, ell=2, preserve_happy=False, direct_check=True).sat


def test_non_convex_and_non_empty_quad_rejected() -> None:
    # 4 points with 1 interior point: outer triangle (0,1,2) + interior point 3.
    # Unique triangulation has 6 edges; NO interior edge is flippable because every
    # pair of triangles sharing an interior edge forms a non-convex dart!
    dart = [(0, 0), (10, 0), (5, 10), (5, 3)]
    ctx = GeometryContext(dart)
    assert len(ctx.flips) == 0
    t_dart = frozenset({(0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)})
    ok, msg, _ = ctx.validate_triangulation(t_dart, direct_check=True)
    assert ok, msg

    # 5 points: outer square (0,1,2,3) + interior point 4 strictly inside quad (0,1,2,3).
    # Quad (0,1,2,3) is convex, but NOT empty, so neither (0,2)->(1,3) nor (1,3)->(0,2) is allowed!
    sq_plus = [(0, 0), (10, 0), (10, 10), (0, 10), (4, 7)]
    ok_q, _ = is_empty_convex_quad_direct(sq_plus, 0, 2, 1, 3)
    assert not ok_q
    ctx5 = GeometryContext(sq_plus)
    assert ((0, 2), (1, 3)) not in ctx5.flip_lookup
    assert ((1, 3), (0, 2)) not in ctx5.flip_lookup


def test_float_and_batch_mismatch_rejected(tmp_path: Path) -> None:
    from verify_independent import parse_points

    with pytest.raises(ValueError):
        parse_points([[0.0, 0], [1, 0], [0, 1]])  # type: ignore[list-item]

    pts = [(0, 0), (10, 1), (13, 9), (5, 14), (-2, 8)]
    t0 = sorted([list(e) for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2), (0, 3)]])
    t1 = sorted([list(e) for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (1, 3), (1, 4)]])
    bad_batch = tmp_path / "bad_batch.json"
    bad_batch.write_text(
        json.dumps(
            [
                {
                    "name": "wrong_expected",
                    "points": [list(p) for p in pts],
                    "t0": t0,
                    "t_target": t1,
                    "expected_d_free": 1,
                    "expected_d_happy": 2,
                }
            ]
        ),
        encoding="utf-8",
    )
    assert cmd_check_batch(bad_batch) == 1


def test_bfs_vs_pysat_random_convex_and_nonconvex() -> None:
    """Cross-verify independent BFS against from-scratch PySAT on 60 random
    n = 5, 6, 7 non-convex and convex pairs for BOTH d_p^free and d_p^happy."""
    rng = random.Random(20261125)
    tested = 0
    nonconvex_count = 0

    for n in (5, 6, 7):
        num_sets = 15 if n <= 6 else 10
        for _ in range(num_sets):
            pts = random_general_position_points(n, rng, coord_bound=200)
            ctx = GeometryContext(pts)
            if ctx.h < n:
                nonconvex_count += 1
            for _pair in range(2):
                t0 = random_triangulation(ctx, rng)
                t1 = random_triangulation(ctx, rng)
                bfs_free = bfs_parallel_distance(ctx, t0, t1, preserve_happy=False)
                bfs_happy = bfs_parallel_distance(ctx, t0, t1, preserve_happy=True)
                sat_free, _ = exact_parallel_distance_sat(ctx, t0, t1, preserve_happy=False)
                sat_happy, _ = exact_parallel_distance_sat(ctx, t0, t1, preserve_happy=True)
                assert sat_free == bfs_free, f"n={n} free mismatch: sat={sat_free} bfs={bfs_free}"
                assert sat_happy == bfs_happy, f"n={n} happy mismatch: sat={sat_happy} bfs={bfs_happy}"
                # Also verify no-op padding works at d_free + 1 and d_happy + 1
                assert solve_sat_depth(ctx, t0, t1, sat_free + 1, preserve_happy=False).sat
                assert solve_sat_depth(ctx, t0, t1, sat_happy + 1, preserve_happy=True).sat
                tested += 1

    assert tested == 80
    assert nonconvex_count >= 15


def test_cli_check_batch_and_verify_witness(tmp_path: Path) -> None:
    pts = [(0, 0), (10, 1), (13, 9), (5, 14), (-2, 8)]
    ctx = GeometryContext(pts)
    t0 = sorted([list(e) for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2), (0, 3)]])
    t1 = sorted([list(e) for e in [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (1, 3), (1, 4)]])

    batch_file = tmp_path / "batch.json"
    batch_file.write_text(
        json.dumps(
            [
                {
                    "name": "pentagon_test",
                    "points": [list(p) for p in pts],
                    "t0": t0,
                    "t_target": t1,
                    "expected_d_free": 2,
                    "expected_d_happy": 2,
                }
            ]
        ),
        encoding="utf-8",
    )
    assert cmd_check_batch(batch_file) == 0

    # A non-counterexample must return non-zero from --verify-witness
    non_ce = tmp_path / "non_ce.json"
    non_ce.write_text(
        json.dumps({"name": "pentagon_non_ce", "points": [list(p) for p in pts], "t0": t0, "t_target": t1}),
        encoding="utf-8",
    )
    assert cmd_verify_witness(non_ce) == 1
    assert CADICAL_SOLVER_NAME in ("cadical195", "cadical153")


def test_seeds_and_headless_plotter(tmp_path: Path) -> None:
    import plot_witness
    import seeds

    tier_a = seeds.generate_all_tier_a_seeds()
    assert len(tier_a) >= 50
    for rec in tier_a:
        pts = [tuple(p) for p in rec["points"]]
        ctx = GeometryContext(pts)
        t0 = frozenset((u, v) for u, v in rec["t0"])
        t1 = frozenset((u, v) for u, v in rec["t_target"])
        # Verify canonical u < v strictly
        for u, v in rec["t0"] + rec["t_target"]:
            assert 0 <= u < v < ctx.n
        ok0, m0, _ = ctx.validate_triangulation(t0)
        ok1, m1, _ = ctx.validate_triangulation(t1)
        assert ok0, f"{rec['name']} t0: {m0}"
        assert ok1, f"{rec['name']} t1: {m1}"
        assert len((t0 & t1) - ctx.hull_edges) >= 1

    sample = tier_a[0]
    pts0 = [tuple(p) for p in sample["points"]]
    t0 = frozenset((u, v) for u, v in sample["t0"])
    t1 = frozenset((u, v) for u, v in sample["t_target"])
    out_prefix = tmp_path / "plot_test"
    written = plot_witness.render_instance_or_path(
        sample["name"], pts0, t0, t1, out_prefix, formats=("svg", "png")
    )
    assert len(written) == 2
    for p in written:
        assert p.exists() and p.stat().st_size > 1000
