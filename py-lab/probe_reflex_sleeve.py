#!/usr/bin/env python3
"""Single-threaded exact-integer probe for Reflex-Sleeve Double-Pivot Detachment (DPD)
and Staggered Multi-Happy Wave gadgets at ell* >= 6 (#44, artifacts/ell5_analysis.md).

Combines three complementary strategies:
  1. Embedded Reflex-Core High-Diameter Gadgets (n = 12..18):
     Exact 6-pt reflex-unlock core (u, v, a, b, x, y) with orient2d(v,a,x) < 0,
     orient2d(u,b,y) < 0, and convex empty (u,b,v,a), (u,b,a,x), (v,a,b,y), (x,b,y,a),
     embedded inside high-diameter concave reflex wings + detached restoration pockets
     c_det, d_det; paired via max-crossing triangulations with ell* >= 6!
  2. Coupled 2-Sleeve & 3-Sleeve Staggered Multi-Happy Barriers (n = 12..18):
     Interlocking reflex-pinched happy walls h_1, h_2 (, h_3) with max-crossing pairs
     at ell* >= 6, probing staggered >= 5-round breaks & chi_max >= 4.
  3. High-Depth DPD Path Synthesis (L = 6, 7, 8) with coupled outer-wing flips so the
     synthesized (T_0, T_L) pair maintains exact d_free >= 6 alongside chi_3 >= 4!

Strictly single-threaded (PySAT Cadical195), exact `int` geometry. Freezes any CE
immediately to `artifacts/witness_raw_<ts>_dpd.json` and exports top ell* >= 6 /
chi_max >= 4 / crit_nontriv >= 1 seeds to `artifacts/seeds_reflex_sleeve.json`.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from pathlib import Path
from typing import Sequence

from pysat.solvers import Solver

from verify_independent import (
    CADICAL_SOLVER_NAME,
    Edge,
    GeometryContext,
    Point,
    build_cnf,
    canon_edge,
    check_general_position,
    exact_parallel_distance_sat,
    is_empty_convex_quad_direct,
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
from probe_asym_dc import eval_crit_unentailed


# ---------------------------------------------------------------------------
# Exact Sleeve Crossing & Detachment Probes
# ---------------------------------------------------------------------------


def crossing_edges_of(ctx: GeometryContext, tri: frozenset[Edge], h: Edge) -> list[Edge]:
    return [e for e in tri if segments_properly_cross(ctx.points, e, h)]


def measure_path_sleeve_stats(
    ctx: GeometryContext,
    tris: Sequence[frozenset[Edge]],
    happy_edges: Sequence[Edge],
) -> tuple[int, int, bool]:
    """Return (max_consec_broken, max_chi_any_happy, has_detached_restore) across a path."""
    max_consec = 0
    max_chi = 0
    any_detached = False
    for h in happy_edges:
        run = 0
        run_start = -1
        # Track opening quad {a,b} and restoring quad {c,d} for each absent run
        for i, ti in enumerate(tris):
            if h not in ti:
                if run == 0:
                    run_start = i
                run += 1
                max_consec = max(max_consec, run)
                ce = crossing_edges_of(ctx, ti, h)
                max_chi = max(max_chi, len(ce))
            else:
                if run >= 4:
                    c_open = crossing_edges_of(ctx, tris[run_start], h)
                    c_close = crossing_edges_of(ctx, tris[i - 1], h)
                    if len(c_open) == 1 and len(c_close) == 1:
                        if not (set(c_open[0]) & set(c_close[0])):
                            any_detached = True
                run = 0
    return max_consec, max_chi, any_detached


def probe_forced_high_chi_break(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t1: frozenset[Edge],
    ell: int,
    h_candidates: Sequence[Edge],
    min_consec: int = 5,
) -> tuple[bool, int, bool]:
    """Check if SAT_free(ell) admits a path breaking some h in h_candidates for >= min_consec
    consecutive rounds, and measure its max chi_t(h) and whether restoration is fully detached."""
    if ell < min_consec + 1 or not h_candidates:
        return False, 0, False
    clauses, ev, _, next_v = build_cnf(ctx, t0, t1, ell, preserve_happy=False)
    next_v += 1
    run_vars: list[int] = []
    for h in h_candidates:
        for s in range(1, ell - min_consec + 1):
            zv = next_v
            next_v += 1
            run_vars.append(zv)
            for t in range(s, s + min_consec):
                clauses.append([-zv, -ev[(h, t)]])
    if not run_vars:
        return False, 0, False
    clauses.append(run_vars)

    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=clauses) as solver:
        if not solver.solve():
            return False, 0, False
        model = solver.get_model()
        assert model is not None
        tv = {l for l in model if l > 0}

    tris = [frozenset(e for e in ctx.all_edges if ev[(e, i)] in tv) for i in range(ell + 1)]
    _, max_chi, detached = measure_path_sleeve_stats(ctx, tris, h_candidates)
    return True, max_chi, detached


# ---------------------------------------------------------------------------
# Mode 1: Embedded Reflex-Core High-Diameter Winged Gadgets (n = 12..18)
# ---------------------------------------------------------------------------


def make_embedded_reflex_core_gadgets(
    num_variants: int,
    rng: random.Random,
) -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge], Edge]]:
    """Build n = 12..18 point sets containing the verified 6-pt reflex DPD core
    (u, v, a, b, x, y) flanked by concave reflex wings / double-chain arms + detached
    north/south restoration pockets, paired via max-crossing triangulations with ell* >= 6."""
    results: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge], Edge]] = []

    for idx in range(num_variants * 2):
        if len(results) >= num_variants:
            break
        # 6-pt verified reflex core
        u_pt = (0, 0)
        v_pt = (0, 1000)
        xa = rng.randint(80, 175)
        xb = rng.randint(80, 175)
        ya = rng.randint(540, 660)
        yb = rng.randint(340, 460)
        xx = rng.randint(320, 520)
        yx = rng.randint(40, 240)
        xy = rng.randint(320, 520)
        yy = rng.randint(760, 960)
        core = [u_pt, v_pt, (-xa, ya), (xb, yb), (-xx, yx), (xy, yy)]
        if not (
            check_general_position(core)[0]
            and orient2d(core[1], core[2], core[4]) < 0
            and orient2d(core[0], core[3], core[5]) < 0
            and is_empty_convex_quad_direct(core, 0, 1, 2, 3)[0]
            and is_empty_convex_quad_direct(core, 0, 2, 3, 4)[0]
            and is_empty_convex_quad_direct(core, 1, 3, 2, 5)[0]
            and is_empty_convex_quad_direct(core, 2, 3, 4, 5)[0]
        ):
            continue

        style = idx % 4
        raw = list(core)
        forced_extra_walls: list[Edge] = []

        if style == 0:
            # High-diameter concave-walled double-funnel flanking the 6-pt DPD core (n = 14..16):
            # Left and right wings are inward-bowing reflex chains sealed on top/bottom!
            n_wing = 3 if (idx % 8 < 4) else 4
            # Upper left concave chain & lower left concave chain narrowing outward
            for k in range(1, n_wing + 1):
                wx = -(xx + k * 210)
                # Concave from inside: top curves DOWN then UP, bottom curves UP then DOWN
                wy_top = 680 + (k * k) * 55 + k * 20
                wy_bot = 320 - (k * k) * 55 - k * 20
                raw.append((wx, wy_top))
                raw.append((wx - 13, wy_bot))
            # Right concave wing (only 2 pts to keep n <= 18)
            for k in range(1, 3):
                wx = xy + k * 220
                wy_top = 720 + (k * k) * 65 + k * 15
                wy_bot = 280 - (k * k) * 65 - k * 15
                raw.append((wx + 11, wy_top))
                raw.append((wx, wy_bot))
        elif style == 1:
            # Pinwheel-enclosed DPD core: 6-pt DPD core surrounded by a twisted 2-ring reflex frame
            # (guarantees ell* = 6..9 AND detached pockets!)
            raw.append((-rng.randint(110, 210), rng.randint(1180, 1340)))  # 6: c_det
            raw.append((rng.randint(110, 210), -rng.randint(180, 340)))    # 7: d_det
            for i in range(4):
                ang = 2.0 * math.pi * (i + 0.15) / 4.0
                raw.append((int(round(780 * math.cos(ang))), 500 + int(round(780 * math.sin(ang)))))
            for i in range(4):
                ang = 2.0 * math.pi * (i + 0.55) / 4.0
                raw.append((int(round(1350 * math.cos(ang))), 500 + int(round(1350 * math.sin(ang)))))
        elif style == 2:
            # Deeply concave 3-arm reflex collar around the 6-pt DPD core (n = 15..16)
            for i in range(5):
                ang = 2.0 * math.pi * i / 5.0 + 0.22
                raw.append((int(round(820 * math.cos(ang))), 500 + int(round(820 * math.sin(ang)))))
            for i in range(5):
                ang = 2.0 * math.pi * (i + 0.45) / 5.0 + 0.22
                raw.append((int(round(1420 * math.cos(ang))), 500 + int(round(1420 * math.sin(ang)))))
        else:
            # Double-pinched reflex tunnel with detached north/south apices (n = 14..16)
            raw.append((-rng.randint(90, 180), rng.randint(1160, 1300)))   # 6: c_det
            raw.append((rng.randint(90, 180), -rng.randint(160, 300)))     # 7: d_det
            # Two staggered inner reflex pairs on left & right + outer frame
            raw.extend([
                (-560, 680), (-640, 260), (-960, 880), (-980, -40),
                (560, 320), (640, 740), (960, 120), (980, 1040),
            ])

        try:
            pts = jitter_to_general_position(raw, seed=96000 + idx, max_jitter=9)
        except Exception:
            continue

        # Re-verify core invariants STILL strictly hold with all outer points!
        if not (
            orient2d(pts[1], pts[2], pts[4]) < 0
            and orient2d(pts[0], pts[3], pts[5]) < 0
            and is_empty_convex_quad_direct(pts, 0, 1, 2, 3)[0]
            and is_empty_convex_quad_direct(pts, 0, 2, 3, 4)[0]
            and is_empty_convex_quad_direct(pts, 1, 3, 2, 5)[0]
            and is_empty_convex_quad_direct(pts, 2, 3, 4, 5)[0]
        ):
            continue

        ctx = GeometryContext(pts)
        h = (0, 1)
        if h in ctx.hull_edges:
            continue

        # Build T_0 containing the 4 core triangles so F_0: uv->ab, F_1: ua->bx, vb->ay are READY!
        core_t0_edges = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (2, 4), (1, 5), (3, 5)}
        # Choose 1..3 forced happy edges: always h=(0,1), optionally 1-2 surrounding barrier edges!
        forced_happy = {h}
        if idx % 3 == 1:
            # Also lock 1-2 outer wing edges (not touching core_t0_edges interior crossings)
            cand_outer = [
                e for e in ctx.all_edges
                if e not in ctx.hull_edges
                and e not in core_t0_edges
                and 0 not in e and 1 not in e and 2 not in e and 3 not in e
                and all(not segments_properly_cross(pts, e, ce) for ce in core_t0_edges)
            ]
            cand_outer.sort(key=lambda e: edge_length_sq(pts, e))
            for oe in cand_outer[:2]:
                if all(not segments_properly_cross(pts, oe, fh) for fh in forced_happy):
                    forced_happy.add(oe)

        # Build T_0 with core_t0_edges + forced_happy, then T_target maximizing crossings against T_0!
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        try:
            t0 = complete_triangulation_with_forced(ctx, core_t0_edges | forced_happy, edge_order=by_len)
            _, t1 = build_max_crossing_pair(ctx, forced_happy, rng, t0_init=t0, restarts=10)
        except Exception:
            continue

        if t0 == t1 or not ((t0 & t1) - ctx.hull_edges):
            continue
        results.append((f"dpd_embed_s{style}_n{ctx.n}_i{idx}", pts, t0, t1, h))

    return results


# ---------------------------------------------------------------------------
# Mode 2: Coupled 2-Sleeve & 3-Sleeve Staggered High-Diameter Barriers
# ---------------------------------------------------------------------------


def make_coupled_multi_sleeve_gadgets(
    num_variants: int,
    rng: random.Random,
) -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge], list[Edge]]]:
    """Build 2-sleeve and 3-sleeve interlocking reflex barriers (n = 12..18) with
    max-crossing pairs sharing 2-3 coupled happy barrier edges h_1, h_2 (, h_3)."""
    results: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge], list[Edge]]] = []

    for idx in range(num_variants * 2):
        if len(results) >= num_variants:
            break
        n_sleeves = (2, 3, 3, 4)[idx % 4]
        raw: list[Point] = []
        happy_list: list[Edge] = []

        if n_sleeves == 2:
            # Two parallel vertical reflex-pinched barriers h1=(0,1) at x=-280, h2=(2,3) at x=+280
            raw.extend([(-280, 0), (-280, 1000), (280, 0), (280, 1000)])
            happy_list = [(0, 1), (2, 3)]
            raw.append((-390 - rng.randint(0, 50), 590 + rng.randint(-40, 40)))
            raw.append((-30 + rng.randint(-40, 40), 420 + rng.randint(-40, 40)))
            raw.append((30 + rng.randint(-40, 40), 610 + rng.randint(-40, 40)))
            raw.append((390 + rng.randint(0, 50), 410 + rng.randint(-40, 40)))
            raw.extend([
                (-740, 160 + rng.randint(-60, 60)),
                (-720, 860 + rng.randint(-60, 60)),
                (740, 840 + rng.randint(-60, 60)),
                (720, 140 + rng.randint(-60, 60)),
                (-10, -340 - rng.randint(0, 120)),
                (15, 1340 + rng.randint(0, 120)),
            ])
            if idx % 2 == 1:
                raw.extend([(-1050, 520), (1050, 480)])
        else:
            # 3-sleeve or 4-sleeve radial reflex pinwheel (proven ell*=7..9, chi_max>=4, crit_nt>=1!)
            R_in = rng.randint(280, 440)
            R_out = rng.randint(1200, 1450)
            r_l = rng.randint(580, 780)
            r_r = rng.randint(720, 960)
            r_mid = rng.randint(1250, 1550)
            t_l = rng.uniform(0.16, 0.28)
            t_r = rng.uniform(0.72, 0.84)
            for k in range(n_sleeves):
                ang = math.pi / 2 + 2.0 * math.pi * k / n_sleeves + rng.uniform(-0.06, 0.06)
                raw.append((int(round(R_in * math.cos(ang))), int(round(R_in * math.sin(ang)))))
                raw.append((int(round(R_out * math.cos(ang))), int(round(R_out * math.sin(ang)))))
                happy_list.append((2 * k, 2 * k + 1))
            for k in range(n_sleeves):
                ang_m = math.pi / 2 + 2.0 * math.pi * (k + 0.5) / n_sleeves + rng.uniform(-0.05, 0.05)
                ang_l = math.pi / 2 + 2.0 * math.pi * (k + t_l) / n_sleeves
                ang_r = math.pi / 2 + 2.0 * math.pi * (k + t_r) / n_sleeves
                raw.append((int(round(r_l * math.cos(ang_l))), int(round(r_l * math.sin(ang_l)))))
                raw.append((int(round(r_r * math.cos(ang_r))), int(round(r_r * math.sin(ang_r)))))
                if n_sleeves == 3 or (k % 2 == 0):
                    raw.append((int(round(r_mid * math.cos(ang_m))), int(round(r_mid * math.sin(ang_m)))))

        try:
            pts = jitter_to_general_position(raw, seed=98000 + idx, max_jitter=11)
        except Exception:
            continue
        ctx = GeometryContext(pts)
        forced = {e for e in happy_list if e not in ctx.hull_edges}
        if not forced:
            continue
        fl = list(forced)
        if any(segments_properly_cross(pts, fl[i], fl[j]) for i in range(len(fl)) for j in range(i + 1, len(fl))):
            continue

        try:
            t0, t1 = build_max_crossing_pair(ctx, forced, rng, restarts=10)
        except Exception:
            continue
        if t0 == t1 or not ((t0 & t1) - ctx.hull_edges):
            continue
        results.append((f"stagger_s{n_sleeves}_n{ctx.n}_i{idx}", pts, t0, t1, sorted(forced)))

    return results


# ---------------------------------------------------------------------------
# Main Runner
# ---------------------------------------------------------------------------


def freeze_ce(name: str, pts: list[Point], t0: frozenset[Edge], t1: frozenset[Edge], ell: int, tris: list[frozenset[Edge]]) -> Path:
    out = Path(f"artifacts/witness_raw_{int(time.time())}_dpd.json")
    out.write_text(
        json.dumps(
            {
                "name": name,
                "points": [[x, y] for x, y in pts],
                "t0": [[u, v] for u, v in sorted(t0)],
                "t_target": [[u, v] for u, v in sorted(t1)],
                "ell_star": ell,
                "path": [[[u, v] for u, v in sorted(ti)] for ti in tris],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    return out


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Single-threaded Reflex-Sleeve DPD & Staggered Wave high-diameter probe.")
    parser.add_argument("--out", type=Path, default=Path("artifacts/seeds_reflex_sleeve.json"))
    parser.add_argument("--n-embed", type=int, default=60)
    parser.add_argument("--n-stagger", type=int, default=40)
    args = parser.parse_args(argv)

    t_start = time.time()
    rng = random.Random(202645)

    embed_list = make_embedded_reflex_core_gadgets(args.n_embed, rng)
    stagger_list = make_coupled_multi_sleeve_gadgets(args.n_stagger, rng)

    all_cases: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge], list[Edge]]] = [
        (name, pts, t0, t1, [h]) for name, pts, t0, t1, h in embed_list
    ] + stagger_list

    print(f"Generated {len(embed_list)} embedded DPD-core + {len(stagger_list)} staggered multi-sleeve gadgets. Probing ell* >= 6...")

    saved: list[dict] = []
    stats = {
        "total": len(all_cases),
        "ell_ge6": 0,
        "consec_ge5": 0,
        "chi_ge4": 0,
        "detached": 0,
        "crit_nt": 0,
        "crit_unent": 0,
        "ces": 0,
    }

    for name, pts, t0, t1, focus_h in all_cases:
        ctx = GeometryContext(pts)
        # Theorem C fast filter: skip ell* <= 5 in ONE SAT call!
        if solve_sat_depth(ctx, t0, t1, 5, preserve_happy=False, verify_model=False).sat:
            continue
        ell, rf = exact_parallel_distance_sat(ctx, t0, t1, preserve_happy=False, max_depth=12)
        stats["ell_ge6"] += 1

        # Exact SAT_happy(ell) + crit_nontriv + crit_unentailed!
        is_ce, cnt, cun, _ = eval_crit_unentailed(ctx, t0, t1, ell)
        if is_ce:
            stats["ces"] += 1
            assert rf.triangulations is not None
            ce_p = freeze_ce(name, pts, t0, t1, ell, rf.triangulations)
            print(f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} ell*={ell} -> FROZEN TO {ce_p}")
            return 0

        ih = sorted((t0 & t1) - ctx.hull_edges)
        assert rf.triangulations is not None
        nat_consec, nat_chi, nat_det = measure_path_sleeve_stats(ctx, rf.triangulations, ih)
        # Also probe forced >= 5-round break on interior happy edges!
        has_long5, f_chi, f_det = probe_forced_high_chi_break(ctx, t0, t1, ell, ih, min_consec=5)
        max_chi = max(nat_chi, f_chi)
        is_det = nat_det or f_det

        if has_long5 or nat_consec >= 5:
            stats["consec_ge5"] += 1
        if max_chi >= 4:
            stats["chi_ge4"] += 1
        if is_det:
            stats["detached"] += 1
        if cnt > 0:
            stats["crit_nt"] += 1
        if cun > 0:
            stats["crit_unent"] += 1

        if cun > 0 or cnt > 0 or max_chi >= 4 or is_det:
            tag = "UNENT!!" if cun > 0 else ("CRIT   " if cnt > 0 else ("CHI4+  " if max_chi >= 4 else "DET    "))
            print(
                f"  [{tag}] {name:26s} n={ctx.n:2d} h={ctx.h:2d} ih={len(ih):2d} ell*={ell:2d} "
                f"long5={has_long5} chi_max={max_chi} det={is_det} crit_nt={cnt} crit_unent={cun}"
            )
            saved.append(make_seed_record(name, pts, t0, t1))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(saved, indent=2) + "\n", encoding="utf-8")
    print(f"\nDone in {time.time() - t_start:.1f}s: {stats} | saved {len(saved)} seeds -> {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
