#!/usr/bin/env python3
"""Targeted single-threaded probe for:
1. Convex-Bay Double-Chain Hypothesis (m = 4..8): classic Hurtado-Noy-Urrutia double chain
   C(U, L) sealed by happy chain + bay edges, with 1-3 convex-bay apex vertices or full
   outer convex shell above U and below L (testing whether O(log m) convex-bay flips or
   multi-way wave splitting beats d_p^happy = 2m - 3).
2. 3-Wing Triple-Chain Pseudotriangle with outer convex bays & Concentric Double-Chain Ring
   with dented reflex bays.

Strictly single-threaded (PySAT Cadical195) and exact arbitrary-precision `int` geometry.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path
from typing import Sequence

from verify_independent import (
    Edge,
    GeometryContext,
    Point,
    canon_edge,
    check_general_position,
    exact_parallel_distance_sat,
    orient2d,
    segments_properly_cross,
    solve_sat_depth,
)
from seeds import (
    build_max_crossing_pair,
    complete_triangulation_with_forced,
    edge_length_sq,
    jitter_to_general_position,
    make_seed_record,
)
import random


def make_double_chain_convex_bay(
    m: int,
    bay_mode: str,
    bay_tri_mode: str = "fan_mid",
    curv: int = 8,
    gap_y: int = 22000,
    step_x: int = 200,
) -> tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]:
    """Build C(U, L) with m points on upper smile U (y = +gap_y + curv*(x/20)^2)
    and m points on lower frown L (y = -gap_y - curv*(x/20)^2), plus convex bay
    vertices above U and below L.

    All chain edges of U, L, left/right channel ends, and all exterior bay triangles
    are identical in T0 and T_target (hence happy edges!). Inside C(U, L):
      T0 = T_bot (fan from U[0] to L[1..m-1], fan from L[m-1] to U[1..m-2])
      T1 = T_top (fan from L[0] to U[1..m-1], fan from U[m-1] to L[1..m-2])
    When happy edges are locked, d_p^happy = 2m - 3 exactly.
    """
    raw_pts: list[Point] = []
    # U[0..m-1]: smile \_/ curving down in middle, up at ends
    xs = [int(round((i - (m - 1) / 2.0) * step_x)) for i in range(m)]
    max_x = max(abs(x) for x in xs)
    sag = curv * (max_x // 20) ** 2

    for i, x in enumerate(xs):
        y = gap_y + curv * (x // 20) ** 2 + i * 3
        raw_pts.append((x, y))
    for j, x in enumerate(xs):
        y = -(gap_y + curv * (x // 20) ** 2) - j * 5
        raw_pts.append((x + 7, y))

    U = list(range(m))
    L = list(range(m, 2 * m))
    y_u_end = gap_y + sag

    bay_top: list[int] = []
    bay_bot: list[int] = []

    if bay_mode == "apex_low":
        # Single apex INSIDE the smile chord (u_0, u_{m-1}), just above the bottom of U!
        bay_top.append(len(raw_pts))
        raw_pts.append((11, gap_y + max(80, sag // 5)))
        bay_bot.append(len(raw_pts))
        raw_pts.append((-13, -(gap_y + max(80, sag // 5))))
    elif bay_mode == "apex_high":
        # Single apex ABOVE the smile chord (u_0, u_{m-1})
        bay_top.append(len(raw_pts))
        raw_pts.append((13, y_u_end + sag + 1500))
        bay_bot.append(len(raw_pts))
        raw_pts.append((-17, -(y_u_end + sag + 1500)))
    elif bay_mode == "bay3_arch":
        # 3 convex-arch vertices above U and 3 below L
        for idx_b, frac in enumerate((-0.45, 0.0, 0.45)):
            bx = int(round(frac * max_x * 1.1))
            # Convex dome curving UPWARD above y_u_end
            by = y_u_end + int(round((1.0 - 0.6 * frac * frac) * (sag + 1800))) + idx_b * 7
            bay_top.append(len(raw_pts))
            raw_pts.append((bx, by))
            bay_bot.append(len(raw_pts))
            raw_pts.append((bx - 9, -by - idx_b * 5))
    elif bay_mode == "outer_shell":
        # Symmetric outer convex shell enclosing C(U, L): m-1 upper arch + m-1 lower arch + left/right caps
        r_b = max(2, m - 1)
        for idx_b in range(r_b):
            t = (idx_b + 0.5) / r_b  # in (0, 1)
            frac = 2.0 * t - 1.0  # in (-1, 1)
            bx = int(round(frac * (max_x + step_x * 0.4)))
            by = y_u_end + int(round((1.0 - 0.55 * frac * frac) * (sag + 2400))) + idx_b * 5
            bay_top.append(len(raw_pts))
            raw_pts.append((bx, by))
            bay_bot.append(len(raw_pts))
            raw_pts.append((bx - 11, -by - idx_b * 3))
        # Left & right cap vertices on x-axis outside channel ends
        raw_pts.append((-(max_x + step_x * 2), 19))
        raw_pts.append((max_x + step_x * 2, -23))
    elif bay_mode == "low_dome3":
        # 3 vertices nestled CLOSE above U (just above U[i] curve, curving convexly!)
        for idx_b, frac in enumerate((-0.42, 0.02, 0.44)):
            bx = int(round(frac * max_x))
            y_curve = gap_y + curv * (bx // 20) ** 2
            by = y_curve + max(250, sag // 2) + (200 if idx_b == 1 else 0)
            bay_top.append(len(raw_pts))
            raw_pts.append((bx, by))
            bay_bot.append(len(raw_pts))
            raw_pts.append((bx + 5, -by - 11))
    else:
        raise ValueError(f"Unknown bay_mode={bay_mode}")

    pts = jitter_to_general_position(raw_pts, seed=7000 + m * 31 + hash(bay_mode) % 997)
    ctx = GeometryContext(pts)

    # Forced channel boundary edges
    chain_edges = (
        {canon_edge(U[i], U[i + 1]) for i in range(m - 1)}
        | {canon_edge(L[i], L[i + 1]) for i in range(m - 1)}
        | {canon_edge(U[0], L[0]), canon_edge(U[m - 1], L[m - 1])}
    )

    # Channel interiors: T_bot vs T_top
    t0_in = {canon_edge(U[0], L[j]) for j in range(1, m)} | {
        canon_edge(U[i], L[m - 1]) for i in range(1, m - 1)
    }
    t1_in = {canon_edge(L[0], U[i]) for i in range(1, m)} | {
        canon_edge(L[j], U[m - 1]) for j in range(1, m - 1)
    }

    # Build IDENTICAL exterior triangulation for T0 and T1!
    ext_forced = set(ctx.hull_edges) | chain_edges
    # Prefer specific bay triangulation style above U and below L
    ext_candidates = [
        e
        for e in ctx.all_edges
        if e not in ext_forced
        and e not in t0_in
        and e not in t1_in
        and all(not segments_properly_cross(pts, e, x) for x in ext_forced | t0_in | t1_in)
    ]

    if bay_tri_mode == "short":
        ext_candidates.sort(key=lambda e: edge_length_sq(pts, e))
    elif bay_tri_mode == "fan_mid":
        # Prefer edges incident to bay vertices (so triangles directly above U[i]-U[i+1] use bay apices!)
        bay_set = set(bay_top) | set(bay_bot)
        ext_candidates.sort(
            key=lambda e: (
                0 if (e[0] in bay_set or e[1] in bay_set) else 1,
                edge_length_sq(pts, e),
            )
        )
    elif bay_tri_mode == "long":
        ext_candidates.sort(key=lambda e: -edge_length_sq(pts, e))

    ext = set(ext_forced)
    for e in ext_candidates:
        if len(ext | t0_in) == ctx.expected_edge_count:
            break
        if all(not segments_properly_cross(pts, e, x) for x in ext):
            ext.add(e)

    t0 = frozenset(ext | t0_in)
    t1 = frozenset(ext | t1_in)
    name = f"convbay_dc_m{m}_{bay_mode}_{bay_tri_mode}"
    return name, pts, t0, t1


def make_three_wing_convex_bay(
    m: int,
    n_bay_per_side: int,
    seed_val: int,
) -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """3-wing triple-chain pseudotriangle with 1..3 convex-bay vertices arching outside
    each of the 3 reflex chains, testing BOTH sealed-bay happy walls and sparse-happy pairs."""
    rng = random.Random(seed_val)
    R = 1600
    tips = [
        (
            R * math.cos(math.pi / 2 + 2.0 * math.pi * k / 3.0),
            R * math.sin(math.pi / 2 + 2.0 * math.pi * k / 3.0),
        )
        for k in range(3)
    ]
    raw_pts: list[Point] = [(int(round(x)), int(round(y))) for x, y in tips]
    chains: list[list[int]] = [[0], [1], [2]]

    for k in range(3):
        x0, y0 = tips[k]
        x1, y1 = tips[(k + 1) % 3]
        for s in range(1, m - 1):
            t = s / (m - 1)
            lx = x0 * (1.0 - t) + x1 * t
            ly = y0 * (1.0 - t) + y1 * t
            pull = 0.45 * (4.0 * t * (1.0 - t))
            chains[k].append(len(raw_pts))
            raw_pts.append((int(round(lx * (1.0 - pull))), int(round(ly * (1.0 - pull)))))
        chains[k].append((k + 1) % 3)

    # Outer convex bay vertices arching OUTWARD beyond each side (tip[k], tip[k+1])!
    bay_verts: list[int] = []
    for k in range(3):
        x0, y0 = tips[k]
        x1, y1 = tips[(k + 1) % 3]
        # Outward normal from origin through midpoint
        mx, my = (x0 + x1) * 0.5, (y0 + y1) * 0.5
        for b in range(n_bay_per_side):
            t = (b + 1.0) / (n_bay_per_side + 1.0)
            lx = x0 * (1.0 - t) + x1 * t
            ly = y0 * (1.0 - t) + y1 * t
            push = 0.35 + 0.25 * (4.0 * t * (1.0 - t))
            px = lx + mx * push
            py = ly + my * push
            bay_verts.append(len(raw_pts))
            raw_pts.append((int(round(px)), int(round(py))))

    pts = jitter_to_general_position(raw_pts, seed=seed_val, max_jitter=11)
    ctx = GeometryContext(pts)

    # Wall edges of the 3 reflex chains
    wall_edges: set[Edge] = set()
    for k in range(3):
        ch = chains[k]
        for i in range(len(ch) - 1):
            wall_edges.add(canon_edge(ch[i], ch[i + 1]))

    results: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []

    # Variant A: Seal ALL 3 reflex chain walls + identical bay triangulations (max-crossing inside pseudotriangle!)
    # Identify edges strictly outside the pseudotriangle (incident to bay_verts or crossing outside)
    bay_set = set(bay_verts)
    # Build t0, t1 with wall_edges forced AND identical bay triangulation (edges incident to bay_verts)
    ext_forced = set(ctx.hull_edges) | wall_edges
    bay_edges = [
        e
        for e in ctx.all_edges
        if (e[0] in bay_set or e[1] in bay_set)
        and e not in ext_forced
        and all(not segments_properly_cross(pts, e, w) for w in ext_forced)
    ]
    bay_edges.sort(key=lambda e: edge_length_sq(pts, e))
    sealed = set(ext_forced)
    for e in bay_edges:
        if all(not segments_properly_cross(pts, e, x) for x in sealed):
            sealed.add(e)
    # Now build max-crossing pair inside the remaining pseudotriangle cavity!
    t0_a, t1_a = build_max_crossing_pair(ctx, sealed, rng, restarts=10)
    results.append((f"threewing_sealed_m{m}_b{n_bay_per_side}", pts, t0_a, t1_a))

    # Variant B: Lock ONLY 3 middle wall edges (1 per reflex chain) + max-crossing pair!
    sparse_h = {
        canon_edge(chains[k][len(chains[k]) // 2 - 1], chains[k][len(chains[k]) // 2])
        for k in range(3)
    }
    t0_b, t1_b = build_max_crossing_pair(ctx, sparse_h, rng, restarts=10)
    results.append((f"threewing_sparse3_m{m}_b{n_bay_per_side}", pts, t0_b, t1_b))

    return results


def make_dented_spiral_ring_seeds(seed_val: int = 7500) -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """Concentric double-chain / dented-outer-ring variants inspired by `evo_g3_n16_50`
    (outer ring with 1..3 inward reflex dents + inner ring, or 3 concentric rings)."""
    results: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    for k, n_dents, s_off in [(6, 1, 0), (6, 2, 1), (7, 1, 2), (7, 2, 3), (8, 1, 4), (8, 2, 5), (8, 3, 6)]:
        rng = random.Random(seed_val + s_off)
        raw_pts: list[Point] = []
        outer = []
        inner = []
        dent_indices = {(i * k) // n_dents for i in range(n_dents)}
        for i in range(k):
            ang = 2.0 * math.pi * i / k
            # Pull dent vertices INWARD behind the chord of their neighbors (just like vertex 2 in evo_g3_n16_50!)
            rad = 940 if i in dent_indices else 1400
            outer.append(len(raw_pts))
            raw_pts.append((int(round(rad * math.cos(ang))), int(round(rad * math.sin(ang)))))
        for j in range(k):
            ang = 2.0 * math.pi * (j + 0.35) / k
            rad = 420
            inner.append(len(raw_pts))
            raw_pts.append((int(round(rad * math.cos(ang))), int(round(rad * math.sin(ang)))))

        pts = jitter_to_general_position(raw_pts, seed=seed_val + s_off, max_jitter=9)
        ctx = GeometryContext(pts)

        # Lock the chord(s) bridging over each dent + 1-2 radial spokes!
        forced: set[Edge] = set()
        for di in sorted(dent_indices):
            chord = canon_edge(outer[(di - 1) % k], outer[(di + 1) % k])
            if chord not in ctx.hull_edges and all(not segments_properly_cross(pts, chord, x) for x in forced):
                forced.add(chord)
            # Also lock the two dent legs if non-hull
            for nb in ((di - 1) % k, (di + 1) % k):
                leg = canon_edge(outer[di], outer[nb])
                if leg not in ctx.hull_edges and all(not segments_properly_cross(pts, leg, x) for x in forced):
                    forced.add(leg)
        # Add 1 radial spoke from a non-dent outer vertex to inner
        for i in range(k):
            if i not in dent_indices:
                sp = canon_edge(outer[i], inner[i])
                if sp not in ctx.hull_edges and all(not segments_properly_cross(pts, sp, x) for x in forced):
                    forced.add(sp)
                    break

        t0, t1 = build_max_crossing_pair(ctx, forced, rng, restarts=10)
        results.append((f"dented_ring_2x{k}_dents{n_dents}", pts, t0, t1))

    return results


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Single-threaded Convex-Bay Double-Chain & 3-Wing probe.")
    parser.add_argument(
        "--out-seeds",
        type=Path,
        default=Path("artifacts/seeds_convex_bay.json"),
        help="Output JSON for generated convex-bay & dented-ring seeds",
    )
    parser.add_argument(
        "--max-depth",
        type=int,
        default=15,
        help="Max SAT depth (default: 15)",
    )
    args = parser.parse_args(argv)

    instances: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []

    # 1. Convex-Bay Double-Chains m = 4, 5, 6, 7, 8
    for m in (4, 5, 6, 7, 8):
        modes = ["apex_low", "apex_high", "bay3_arch", "low_dome3"]
        if m <= 7:
            modes.append("outer_shell")
        for bmode in modes:
            for tmode in ("fan_mid", "short"):
                try:
                    instances.append(make_double_chain_convex_bay(m, bmode, tmode))
                except Exception as exc:
                    print(f"  [skip] m={m} {bmode}/{tmode}: {exc}")

    # 2. 3-Wing Triple-Chain with outer convex bays
    for m, nb, sv in [(4, 1, 7201), (4, 2, 7202), (5, 1, 7203), (5, 2, 7204), (6, 1, 7205)]:
        instances.extend(make_three_wing_convex_bay(m, nb, sv))

    # 3. Dented Spiral Rings (evo_g3_n16_50 inspired)
    instances.extend(make_dented_spiral_ring_seeds())

    # Validate & export all seeds
    records: list[dict] = []
    t_start = time.time()
    ce_found = []
    ge5_count = 0
    broken_run4 = []

    for name, pts, t0, t1 in instances:
        rec = make_seed_record(name, pts, t0, t1)
        records.append(rec)

    args.out_seeds.parent.mkdir(parents=True, exist_ok=True)
    args.out_seeds.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    print(f"Generated & validated {len(records)} convex-bay / 3-wing / dented-ring seeds -> {args.out_seeds}")

    # Single-threaded exact PySAT probe (up to n <= 20; skip huge m=8 outer_shell if too big for quick probe)
    for name, pts, t0, t1 in instances:
        ctx = GeometryContext(pts)
        if ctx.n > 22:
            print(f"  {name:36s} n={ctx.n:2d} (skipped quick PySAT probe; exported to JSON)")
            continue
        t_i = time.time()
        d_free, res_f = exact_parallel_distance_sat(
            ctx, t0, t1, preserve_happy=False, max_depth=args.max_depth
        )
        res_h = solve_sat_depth(ctx, t0, t1, d_free, preserve_happy=True)
        dt = time.time() - t_i
        ih = sorted((t0 & t1) - ctx.hull_edges)
        max_run = 0
        assert res_f.triangulations is not None
        for h in ih:
            run = 0
            for ti in res_f.triangulations:
                if h not in ti:
                    run += 1
                    max_run = max(max_run, run)
                else:
                    run = 0
        if d_free >= 5:
            ge5_count += 1
        if max_run >= 4:
            broken_run4.append((name, ctx.n, d_free, max_run))

        if not res_h.sat:
            ce_found.append((name, ctx.n, d_free))
            ts = int(time.time())
            ce_path = Path(f"artifacts/witness_raw_{ts}_pyprobe.json")
            ce_payload = {
                "name": name,
                "points": [[x, y] for x, y in pts],
                "t0": [[u, v] for u, v in sorted(t0)],
                "t_target": [[u, v] for u, v in sorted(t1)],
                "ell_star": d_free,
                "path": [[[u, v] for u, v in sorted(ti)] for ti in res_f.triangulations],
            }
            ce_path.write_text(json.dumps(ce_payload, indent=2) + "\n", encoding="utf-8")
            print(
                f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} d_free={d_free} SAT_happy({d_free})=UNSAT "
                f"-> FROZEN to {ce_path}"
            )
        else:
            print(
                f"  {name:36s} n={ctx.n:2d} h={ctx.h:2d} ih={len(ih):2d} "
                f"d_free={d_free:2d} nat_run={max_run} ({dt:.2f}s) [happy-ok]"
            )

    print(
        f"Probe complete in {time.time() - t_start:.1f}s: {len(records)} seeds, "
        f"d_free>=5: {ge5_count}, natural_run>=4: {len(broken_run4)}, CEs: {len(ce_found)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
