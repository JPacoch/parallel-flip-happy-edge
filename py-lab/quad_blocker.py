#!/usr/bin/env python3
"""Surgical Quad-Blocking Search Engine (exact integer/rational geometry + PySAT).

Implements verifier's Theorem B / Quad-Blocking operator (#17, artifacts/theory_notes.md)
using exact 2D half-plane intersection (Sutherland-Hodgman over exact `Fraction`, snapped
to exact `int` lattice points and verified with exact `int` `orient2d`):

Given an instance (points, t0, t_target) with ell* >= 5 where SAT_free(ell*) admits
a happy-breaking path P_free (with >= 4 consecutive broken steps):
  1. Solve SAT_happy(ell*) -> P_happy. If UNSAT -> COUNTEREXAMPLE FOUND!
  2. Collect flip quads Q_kill used in P_happy and NOT used in P_free.
  3. For each Q_kill and each candidate movable vertex w:
     - Form exact half-plane constraints on w so all T0 triangles, all T1 triangles,
       all P_free flip quads remain strictly valid (convex & empty), AND Q_kill becomes
       strictly non-convex (for w in Q_kill) or non-empty (for w not in Q_kill)!
     - Clip a large bounding box by those exact half-planes.
     - If the feasible polygon is non-empty, snap its interior to an exact `int` point
       (re-scaling coordinates by 2x if needed so an integer point exists strictly inside!),
       verify with exact `int` geometry, check d_free didn't drop, and re-solve SAT_happy!
"""

from __future__ import annotations

import argparse
import json
import random
import time
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from pysat.solvers import Solver

from verify_independent import (
    CADICAL_SOLVER_NAME,
    Edge,
    GeometryContext,
    Point,
    build_cnf,
    check_general_position,
    exact_parallel_distance_sat,
    is_empty_convex_quad_direct,
    orient2d,
    parse_edges,
    parse_points,
    solve_sat_depth,
)


def solve_forced_long_happy_break(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    ell: int,
    min_run: int = 4,
) -> tuple[bool, list[frozenset[Edge]] | None, list[list[tuple[Edge, Edge]]] | None]:
    """Find a valid SAT_free(ell) path keeping >=1 interior happy edge absent for >= min_run
    consecutive intermediate states."""
    interior_happy = sorted((t0 & t_target) - ctx.hull_edges)
    if not interior_happy or ell < min_run + 1:
        return False, None, None

    clauses, edge_var, flip_var, next_var = build_cnf(ctx, t0, t_target, ell, preserve_happy=False)
    next_var += 1

    run_vars: list[int] = []
    for h in interior_happy:
        for s in range(1, ell - min_run + 1):
            zv = next_var
            next_var += 1
            run_vars.append(zv)
            for t in range(s, s + min_run):
                clauses.append([-zv, -edge_var[(h, t)]])

    if not run_vars:
        return False, None, None
    clauses.append(run_vars)

    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=clauses) as solver:
        if not solver.solve():
            return False, None, None
        model = solver.get_model()
        assert model is not None
        true_vars = {lit for lit in model if lit > 0}

    tris = [
        frozenset(e for e in ctx.all_edges if edge_var[(e, i)] in true_vars)
        for i in range(ell + 1)
    ]
    flips = [
        [
            (ctx.flips[f_idx].old_edge, ctx.flips[f_idx].new_edge)
            for f_idx in range(len(ctx.flips))
            if flip_var[(f_idx, i)] in true_vars
        ]
        for i in range(ell)
    ]
    ok, msg, _ = ctx.verify_parallel_path(tris, flips_per_round=flips)
    assert ok, msg
    return True, tris, flips


def extract_used_quads(flips: Sequence[Sequence[tuple[Edge, Edge]]]) -> set[tuple[Edge, Edge]]:
    return {(oe, ne) for rnd in flips for oe, ne in rnd}


def ccw_triangles_of(ctx: GeometryContext, tri_edges: frozenset[Edge]) -> list[tuple[int, int, int]]:
    ok, msg, edge_tris = ctx.validate_triangulation(tri_edges)
    assert ok, msg
    seen: set[tuple[int, int, int]] = set()
    out: list[tuple[int, int, int]] = []
    for tlist in edge_tris.values():
        for a, b, c in tlist:
            if (a, b, c) in seen:
                continue
            seen.add((a, b, c))
            if orient2d(ctx.points[a], ctx.points[b], ctx.points[c]) > 0:
                out.append((a, b, c))
            else:
                out.append((a, c, b))
    return out


# ---------------------------------------------------------------------------
# Exact 2D Half-Plane Clipping (Sutherland-Hodgman over Fraction)
# ---------------------------------------------------------------------------

HalfPlane = tuple[int, int, int]  # a*x + b*y + c > 0


def hp_left_of(pa: Point, pb: Point) -> HalfPlane:
    """Half-plane orient2d(pa, pb, (x, y)) > 0:
    (pb.x - pa.x)*(y - pa.y) - (pb.y - pa.y)*(x - pa.x) > 0
    <=> -(pb.y - pa.y)*x + (pb.x - pa.x)*y + (pb.y - pa.y)*pa.x - (pb.x - pa.x)*pa.y > 0.
    """
    dx = pb[0] - pa[0]
    dy = pb[1] - pa[1]
    return (-dy, dx, dy * pa[0] - dx * pa[1])


def clip_polygon_halfplane(
    poly: list[tuple[Fraction, Fraction]],
    hp: HalfPlane,
) -> list[tuple[Fraction, Fraction]]:
    """Clip convex polygon by a*x + b*y + c >= 0 (strict interior checked afterward)."""
    if not poly:
        return []
    a, b, c = hp
    out: list[tuple[Fraction, Fraction]] = []
    m = len(poly)
    vals = [a * px + b * py + c for px, py in poly]
    for i in range(m):
        j = (i + 1) % m
        vi, vj = vals[i], vals[j]
        pi, pj = poly[i], poly[j]
        if vi >= 0:
            out.append(pi)
        if (vi > 0 and vj < 0) or (vi < 0 and vj > 0):
            t = vi / (vi - vj)
            out.append((pi[0] + t * (pj[0] - pi[0]), pi[1] + t * (pj[1] - pi[1])))
    return out


def find_feasible_int_point(
    halfplanes: Sequence[HalfPlane],
    bound: int,
) -> tuple[Point | None, int]:
    """Find an exact integer point strictly satisfying all halfplanes (a*x + b*y + c > 0).
    Returns (point, scale_factor) where scale_factor=1 means original scale, or 2/4/8 if
    the feasible polygon is non-empty with positive area but smaller than 1 unit wide."""
    B = Fraction(bound)
    poly: list[tuple[Fraction, Fraction]] = [(-B, -B), (B, -B), (B, B), (-B, B)]
    for hp in halfplanes:
        poly = clip_polygon_halfplane(poly, hp)
        if len(poly) < 3:
            return None, 1

    # Check strictly positive area
    area2 = Fraction(0)
    for i in range(len(poly)):
        x0, y0 = poly[i]
        x1, y1 = poly[(i + 1) % len(poly)]
        area2 += x0 * y1 - x1 * y0
    if area2 <= 0:
        return None, 1

    cx = sum(p[0] for p in poly) / len(poly)
    cy = sum(p[1] for p in poly) / len(poly)

    # Verify centroid strictly satisfies every halfplane!
    for a, b, c in halfplanes:
        if a * cx + b * cy + c <= 0:
            return None, 1

    # Try snapping at scale 1, then 4, 16, 64 if needed
    for scale in (1, 4, 16, 64):
        sx = int(round(cx * scale))
        sy = int(round(cy * scale))
        for dx in (0, -1, 1, -2, 2):
            for dy in (0, -1, 1, -2, 2):
                tx, ty = sx + dx, sy + dy
                if all(a * tx + b * ty + c * scale > 0 for a, b, c in halfplanes):
                    return (tx, ty), scale
    return None, 1


def collect_keep_halfplanes_for_vertex(
    pts: list[Point],
    w: int,
    t0_tris: list[tuple[int, int, int]],
    t1_tris: list[tuple[int, int, int]],
    keep_quads_ccw: list[tuple[int, int, int, int]],
) -> list[HalfPlane]:
    """Exact linear constraints on vertex w keeping:
    - every T0 and T1 triangle containing w positively oriented,
    - every keep_quad containing w strictly convex,
    - every keep_quad NOT containing w empty of w (keep w on its current outside half-plane!).
    """
    hps: list[HalfPlane] = []
    # Triangles of T0 and T1 containing w
    for tris in (t0_tris, t1_tris):
        for a, b, c in tris:
            if w == a:
                hps.append(hp_left_of(pts[b], pts[c]))
            elif w == b:
                hps.append(hp_left_of(pts[c], pts[a]))
            elif w == c:
                hps.append(hp_left_of(pts[a], pts[b]))

    # Keep-quads convexity & emptiness
    pw = pts[w]
    for q0, q1, q2, q3 in keep_quads_ccw:
        cyc = (q0, q1, q2, q3)
        if w in cyc:
            idx = cyc.index(w)
            nxt = cyc[(idx + 1) % 4]
            opp = cyc[(idx + 2) % 4]
            prv = cyc[(idx + 3) % 4]
            # 4 CCW turns involving w: (prv, w, nxt), (w, nxt, opp), (opp, prv, w)
            hps.append(hp_left_of(pts[nxt], pts[prv]))  # orient2d(prv, w, nxt) = orient2d(nxt, prv, w) > 0
            hps.append(hp_left_of(pts[nxt], pts[opp]))  # orient2d(w, nxt, opp) = orient2d(nxt, opp, w) > 0
            hps.append(hp_left_of(pts[opp], pts[prv]))  # orient2d(opp, prv, w) > 0
        else:
            # Keep w strictly outside the quad by keeping ONE side where orient2d(qa, qb, pw) < 0!
            # Pick the side with the largest negative margin (most slack for moving w!)
            best_side: HalfPlane | None = None
            best_margin = 0
            for s in range(4):
                qa, qb = cyc[s], cyc[(s + 1) % 4]
                o = orient2d(pts[qa], pts[qb], pw)
                if o < 0 and (-o) > best_margin:
                    best_margin = -o
                    best_side = hp_left_of(pts[qb], pts[qa])  # orient2d(qb, qa, w) > 0 <=> orient2d(qa, qb, w) < 0
            if best_side is not None:
                hps.append(best_side)

    return hps


def check_move_exact(
    new_pts: list[Point],
    t0: frozenset[Edge],
    t1: frozenset[Edge],
    t0_tris: list[tuple[int, int, int]],
    t1_tris: list[tuple[int, int, int]],
    keep_quads: set[tuple[Edge, Edge]],
    kill_quad: tuple[Edge, Edge],
) -> GeometryContext | None:
    ok_k, _ = is_empty_convex_quad_direct(
        new_pts, kill_quad[0][0], kill_quad[0][1], kill_quad[1][0], kill_quad[1][1]
    )
    if ok_k:
        return None
    ok_gp, _ = check_general_position(new_pts)
    if not ok_gp:
        return None
    for a, b, c in t0_tris:
        if orient2d(new_pts[a], new_pts[b], new_pts[c]) <= 0:
            return None
    for a, b, c in t1_tris:
        if orient2d(new_pts[a], new_pts[b], new_pts[c]) <= 0:
            return None
    for (u, v), (u2, v2) in keep_quads:
        ok_q, _ = is_empty_convex_quad_direct(new_pts, u, v, u2, v2)
        if not ok_q:
            return None
    cand_ctx = GeometryContext(new_pts)
    ok0, _, _ = cand_ctx.validate_triangulation(t0)
    if not ok0:
        return None
    ok1, _, _ = cand_ctx.validate_triangulation(t1)
    if not ok1:
        return None
    return cand_ctx


def run_exact_quad_blocking(
    name: str,
    points: list[Point],
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    max_iters: int = 60,
    seed: int = 42,
    verbose: bool = True,
) -> tuple[bool, list[Point], int, int]:
    """Iteratively kill P_happy quads via exact 2D half-plane feasible regions.
    Returns (found_ce, final_points, ell_star, num_blocks)."""
    rng = random.Random(seed)
    pts = list(points)
    ctx = GeometryContext(pts)
    ell_star, _ = exact_parallel_distance_sat(ctx, t0, t_target, preserve_happy=False, max_depth=12)
    if ell_star < 5:
        return False, pts, ell_star, 0

    res_h = solve_sat_depth(ctx, t0, t_target, ell_star, preserve_happy=True)
    if not res_h.sat:
        return True, pts, ell_star, 0

    ok_lb, _, flips_f = solve_forced_long_happy_break(ctx, t0, t_target, ell_star, min_run=4)
    if not ok_lb or flips_f is None:
        return False, pts, ell_star, 0

    t0_tris = ccw_triangles_of(ctx, t0)
    t1_tris = ccw_triangles_of(ctx, t_target)
    keep_quads = extract_used_quads(flips_f)

    blocks = 0
    for it in range(max_iters):
        assert res_h.flips is not None
        happy_quads = extract_used_quads(res_h.flips)
        kill_cands = list(happy_quads - keep_quads)
        rng.shuffle(kill_cands)

        keep_ccw: list[tuple[int, int, int, int]] = []
        for (u, v), (u2, v2) in keep_quads:
            ok_q, ccw = is_empty_convex_quad_direct(pts, u, v, u2, v2)
            assert ok_q and ccw is not None
            keep_ccw.append(ccw)

        max_abs = max(max(abs(x), abs(y)) for x, y in pts)
        bound = max_abs * 4 + 1000
        moved = False

        for kq in kill_cands:
            ok_k, kccw = is_empty_convex_quad_direct(pts, kq[0][0], kq[0][1], kq[1][0], kq[1][1])
            if not ok_k or kccw is None:
                continue
            q0, q1, q2, q3 = kccw
            cyc = (q0, q1, q2, q3)

            # Strategy A: Move one of the 4 vertices of kq to invert one of its 3 turns!
            trial_targets: list[tuple[int, list[HalfPlane]]] = []
            for idx in range(4):
                w = cyc[idx]
                nxt = cyc[(idx + 1) % 4]
                opp = cyc[(idx + 2) % 4]
                prv = cyc[(idx + 3) % 4]
                # Invert (prv, w, nxt) -> orient2d(prv, w, nxt) < 0 <=> orient2d(prv, nxt, w) > 0
                trial_targets.append((w, [hp_left_of(pts[prv], pts[nxt])]))
                # Invert (w, nxt, opp) -> orient2d(opp, nxt, w) > 0
                trial_targets.append((w, [hp_left_of(pts[opp], pts[nxt])]))
                # Invert (opp, prv, w) -> orient2d(prv, opp, w) > 0
                trial_targets.append((w, [hp_left_of(pts[prv], pts[opp])]))

            # Strategy B: Move an external vertex w strictly INSIDE kq (all 4 CCW sides > 0!)
            inside_hps = [
                hp_left_of(pts[q0], pts[q1]),
                hp_left_of(pts[q1], pts[q2]),
                hp_left_of(pts[q2], pts[q3]),
                hp_left_of(pts[q3], pts[q0]),
            ]
            for w in range(len(pts)):
                if w not in cyc:
                    trial_targets.append((w, inside_hps))

            rng.shuffle(trial_targets)
            hp_cache: dict[int, list[HalfPlane]] = {}

            for w, kill_hps in trial_targets:
                if w not in hp_cache:
                    hp_cache[w] = collect_keep_halfplanes_for_vertex(
                        pts, w, t0_tris, t1_tris, keep_ccw
                    )
                cand_pt, scale = find_feasible_int_point(hp_cache[w] + kill_hps, bound)
                if cand_pt is None:
                    continue
                # Avoid coordinate blowup beyond 10^14
                if max_abs * scale > 10**14:
                    continue
                if scale == 1:
                    cand_pts = list(pts)
                    cand_pts[w] = cand_pt
                else:
                    cand_pts = [(x * scale, y * scale) for x, y in pts]
                    cand_pts[w] = cand_pt

                cand_ctx = check_move_exact(cand_pts, t0, t_target, t0_tris, t1_tris, keep_quads, kq)
                if cand_ctx is None:
                    continue

                prev_free = solve_sat_depth(
                    cand_ctx, t0, t_target, ell_star - 1, preserve_happy=False, verify_model=False
                )
                if prev_free.sat:
                    continue

                # Accepted surgical block!
                pts = cand_pts
                ctx = cand_ctx
                blocks += 1
                res_h = solve_sat_depth(ctx, t0, t_target, ell_star, preserve_happy=True)
                if not res_h.sat:
                    if verbose:
                        print(
                            f"  [!!! COUNTEREXAMPLE !!!] {name} at iter={it}, "
                            f"blocks={blocks}, ell*={ell_star}, n={len(pts)}!"
                        )
                    return True, pts, ell_star, blocks
                moved = True
                break
            if moved:
                break

        if not moved:
            break

    if verbose:
        print(f"  {name:34s}: ell*={ell_star}, blocks={blocks:2d}, still SAT_happy")
    return False, pts, ell_star, blocks


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact half-plane Surgical Quad-Blocker.")
    parser.add_argument("seeds_json", type=Path)
    parser.add_argument("--max-n", type=int, default=16)
    parser.add_argument("--max-iters", type=int, default=60)
    parser.add_argument("--out-ce", type=Path, default=Path("artifacts/witness_py_quadblock.json"))
    args = parser.parse_args(argv)

    t_start = time.time()
    seeds = json.loads(args.seeds_json.read_text(encoding="utf-8"))
    tested = 0
    total_blocks = 0
    for idx, s in enumerate(seeds):
        pts = parse_points(s["points"])
        if len(pts) > args.max_n:
            continue
        ctx = GeometryContext(pts)
        t0 = parse_edges(s["t0"], ctx.n)
        t1 = parse_edges(s["t_target"], ctx.n)
        tested += 1
        found, final_pts, ell, blocks = run_exact_quad_blocking(
            s["name"], pts, t0, t1, max_iters=args.max_iters, seed=2026 + idx
        )
        total_blocks += blocks
        if found:
            rec = {
                "name": f"{s['name']}_quadblocked_ce",
                "points": [[x, y] for x, y in final_pts],
                "t0": [[u, v] for u, v in sorted(t0)],
                "t_target": [[u, v] for u, v in sorted(t1)],
                "ell_star": ell,
            }
            args.out_ce.parent.mkdir(parents=True, exist_ok=True)
            args.out_ce.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8")
            print(f"SAVED CANDIDATE COUNTEREXAMPLE -> {args.out_ce} in {time.time() - t_start:.2f}s")
            return 0

    print(
        f"Exact half-plane sweep over {tested} seeds: total_blocks={total_blocks} "
        f"in {time.time() - t_start:.2f}s (no CE yet)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
