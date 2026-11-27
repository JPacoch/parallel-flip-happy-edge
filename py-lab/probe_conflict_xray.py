#!/usr/bin/env python3
"""Diagnostic & Disjoint-Target SAT Synthesis for Triangle-Conflict Serialization (#56):
1. Inspects exact `P_free` (L=8) vs exact `P_happy` (d_free) on `locked_xw_B_delay_h_only_d1`
   under `F_0: uv->ab, F_1: ua->bx, F_2: {ux->bp, ax->bw}, F_3: xw->b t1, absent(ax,xw)`
   to see how `P_happy` eliminated BOTH `ax` and `xw` in <=5 rounds!
2. Forces **zero accidental happy edges** (`e not in T_L` for all non-forced `e in T_0`)
   AND adds a **deep reflex-fan `deg(a) >= 4`** geometry (`n=13..16`) so `d_free` is
   genuinely >= 6..10 while executing `F_0..F_2` (and `F_3: xw -> b t1`)!
Single-threaded PySAT (Cadical195), exact integer geometry.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

from pysat.solvers import Solver

from verify_independent import (
    Edge,
    GeometryContext,
    Point,
    canon_edge,
    exact_parallel_distance_sat,
    is_empty_convex_quad_direct,
    orient2d,
    segments_properly_cross,
    solve_sat_depth,
)
from seeds import (
    complete_triangulation_with_forced,
    edge_length_sq,
    jitter_to_general_position,
)
from probe_conflict_synth import (
    build_free_path_synth_cnf,
    decode_path,
    freeze_ce,
    make_locked_xw_configs,
)


def make_reflex_fan_conflict_configs() -> list[tuple[str, list[Point], set[Edge], set[Edge]]]:
    """Deep reflex-fan around reflex `a` + `ax`-conflict core (n=13..15):
    `a` faces a concave 4-5 vertex reflex fan `x0=x, x1, x2, x3` below/left of `ua`
    so `P_free` sweeps `b` across `ua -> ax -> ax1 -> ax2 -> ax3` while `P_happy`
    must peel a deg(a)>=4 fan around reflex `a`!"""
    base8: list[Point] = [
        (0, 0),        # 0: u
        (0, 1000),     # 1: v
        (-100, 500),   # 2: a (reflex: orient(v,a,x)<0)
        (400, 500),    # 3: b
        (-400, 100),   # 4: x
        (-500, 80),    # 5: w
        (-210, -170),  # 6: p
        (-550, 40),    # 7: t1
    ]
    core_t0 = {
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
        (0, 4), (2, 4), (2, 5), (4, 5),
        (4, 7), (5, 7),
    }

    configs: list[tuple[str, list[Point], set[Edge], set[Edge]]] = []

    # Config E: Deep concave arc behind `w` and `t1` (creates deg(a) >= 4 fan `a-x, a-w, a-c1, a-c2, a-c3`!)
    # Concave chain arcing UP-LEFT from w=(-500,80) around `a`:
    # c1=(-540, 220), c2=(-530, 390), c3=(-470, 580), c4=(-340, 770)
    # Wait: check orient(v, a, c_i): v=(0,1000), a=(-100,500) -> line v->a has x = (y-1000)/5.
    # For y=220 -> x=-156 (c1=-540 left!), y=580 -> x=-84 (c3=-470 left!), y=770 -> x=-46 (c4=-340 left!).
    # Also add pocket t2=(-470,-100), q1=(180,-210), r1=(650,900), r2=(650,100)
    raw_e = list(base8) + [
        (-540, 220),   # 8: c1 (fan from a!)
        (-530, 390),   # 9: c2 (fan from a!)
        (-460, 580),   # 10: c3 (fan from a!)
        (-330, 760),   # 11: c4 (fan from a!)
        (-470, -100),  # 12: t2
        (180, -210),   # 13: q1 (blocks u-p)
    ]
    pts_e = jitter_to_general_position(raw_e, seed=32001, max_jitter=5)
    fan_t0 = set(core_t0) | {(2, 8), (5, 8), (2, 9), (8, 9), (2, 10), (9, 10), (2, 11), (10, 11), (1, 11)}
    configs.append(("reflex_fan4_E_h_only", pts_e, fan_t0, {(0, 1)}))

    # Config F: Concave reflex fan on BOTH sides of `uv` (a has deg>=4 left fan, b has deg>=4 right fan!)
    raw_f: list[Point] = [
        (0, 0),        # 0: u
        (0, 1000),     # 1: v
        (-100, 540),   # 2: a
        (100, 460),    # 3: b
        (-400, 110),   # 4: x
        (-500, 90),    # 5: wL
        (-210, -170),  # 6: pL
        (-550, 50),    # 7: t1L
        (-520, 290),   # 8: c1L
        (-450, 540),   # 9: c2L
        (-320, 760),   # 10: c3L
        (400, 890),    # 11: y
        (500, 910),    # 12: wR
        (210, 1170),   # 13: pR
        (520, 710),    # 14: c1R
        (360, 240),    # 15: c2R
    ]
    pts_f = jitter_to_general_position(raw_f, seed=32002, max_jitter=5)
    fan_f = set(core_t0) | {(2, 8), (5, 8), (2, 9), (8, 9), (2, 10), (9, 10), (1, 10), (1, 11), (3, 11), (3, 12), (11, 12)}
    configs.append(("reflex_fan_twin_F_h_only", pts_f, fan_f, {(0, 1)}))

    return configs


def main() -> int:
    t0_wall = time.time()
    all_cfgs = make_locked_xw_configs() + make_reflex_fan_conflict_configs()

    # Step 1: Diagnose ONE `simF2_F3xw_absAXW` L=8 trace on locked_xw_B_delay_h_only_d1!
    print("=== STEP 1: X-Ray Trace of `simF2_F3xw_absAXW` on locked_xw_B_delay_h_only_d1 ===")
    for cname, pts, core_t0, target_happy in all_cfgs:
        if cname != "locked_xw_B_delay_h_only":
            continue
        ctx = GeometryContext(pts)
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        t0 = None
        for e_blk in by_len:
            if segments_properly_cross(pts, e_blk, (0, 6)) and all(
                not segments_properly_cross(pts, e_blk, x) for x in core_t0 | {(4, 6)}
            ):
                t0 = complete_triangulation_with_forced(ctx, set(core_t0) | {(4, 6), e_blk}, edge_order=by_len)
                break
        assert t0 is not None
        L = 8
        forced_flips = [
            (0, (0, 1), (2, 3)),
            (1, (0, 2), (3, 4)),
            (2, (0, 4), (3, 6)),
            (2, (2, 4), (3, 5)),
            (3, (4, 5), (3, 7)),
        ]
        absent_at = [(t, (0, 1)) for t in range(1, L)] + [(L, (2, 4)), (L, (4, 5))]
        clauses, ev, fv = build_free_path_synth_cnf(ctx, t0, L, forced_flips, absent_at, [(L, (0, 1))], target_happy)
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            assert s.solve()
            mset = {lit for lit in s.get_model() if lit > 0}
            tris_f, flips_f = decode_path(ctx, mset, ev, fv, L)
            tL = tris_f[-1]
        d_free, rf = exact_parallel_distance_sat(ctx, t0, tL, False, max_depth=L)
        rh = solve_sat_depth(ctx, t0, tL, d_free, preserve_happy=True, verify_model=True)
        assert rh.sat and rh.flips is not None
        print(f"  Synthesized L={L} -> actual d_free={d_free}, d_happy={d_free}")
        print(f"  Happy interior edges: {sorted((t0 & tL) - ctx.hull_edges)}")
        print("  P_free (forced L=8):")
        for r, rnd in enumerate(flips_f):
            print(f"    F_{r}: {rnd}")
        print(f"  P_happy (length {d_free}):")
        for r, rnd in enumerate(rh.flips):
            print(f"    H_{r}: {rnd}")
        break

    # Step 2: Disjoint-target (NO accidental interior happy edges!) SAT synthesis across all configs!
    print("\n=== STEP 2: Disjoint-Target (`T_0 ∩ T_L = hull ∪ target_happy`) SAT Synthesis (L=6..10) ===")
    total_synth = 0
    total_ge6 = 0
    max_ell = 0
    for cname, pts, core_t0, target_happy in all_cfgs:
        ctx = GeometryContext(pts)
        if None in (
            ctx.flip_lookup.get(((0, 1), (2, 3))),
            ctx.flip_lookup.get(((0, 2), (3, 4))),
            ctx.flip_lookup.get(((0, 4), (3, 6))),
            ctx.flip_lookup.get(((2, 4), (3, 5))),
            ctx.flip_lookup.get(((4, 5), (3, 7))),
        ):
            continue
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        # Build delay-0 T_0 (with Δuxp present) AND delay-1 T_0 (with 1 edge crossing up)
        t0s: list[tuple[str, frozenset[Edge]]] = []
        if all(not segments_properly_cross(pts, e1, e2) for e1 in {(0, 6), (4, 6)} for e2 in core_t0):
            try:
                t0s.append(("d0", complete_triangulation_with_forced(ctx, set(core_t0) | {(0, 6), (4, 6)}, edge_order=by_len)))
            except Exception:
                pass
        for e_blk in by_len:
            if segments_properly_cross(pts, e_blk, (0, 6)) and all(
                not segments_properly_cross(pts, e_blk, x) for x in core_t0 | {(4, 6)}
            ):
                try:
                    t0s.append(("d1", complete_triangulation_with_forced(ctx, set(core_t0) | {(4, 6), e_blk}, edge_order=by_len)))
                    break
                except Exception:
                    pass

        interior_edges = [e for e in ctx.all_edges if e not in ctx.hull_edges]
        for dtag, t0 in t0s:
            # Force EVERY non-happy interior edge of T_0 to be ABSENT in T_L (forces maximal distance!)
            non_happy_t0 = sorted((t0 - ctx.hull_edges) - target_happy)
            for use_f3 in (False, True):
                mode = "simF2_F3xw" if use_f3 else "simF2"
                for L in (6, 7, 8, 9, 10):
                    forced_flips = [
                        (0, (0, 1), (2, 3)),
                        (1, (0, 2), (3, 4)),
                        (2, (0, 4), (3, 6)),
                        (2, (2, 4), (3, 5)),
                    ]
                    if use_f3:
                        forced_flips.append((3, (4, 5), (3, 7)))
                    absent_at = [(t, (0, 1)) for t in range(1, L)] + [(L, e) for e in non_happy_t0]
                    clauses, ev, fv = build_free_path_synth_cnf(
                        ctx, t0, L, forced_flips, absent_at, [(L, (0, 1))], target_happy
                    )
                    found = 0
                    ge6 = 0
                    printed = False
                    with Solver(name="cadical195", bootstrap_with=clauses) as s:
                        for si in range(12):
                            if not s.solve():
                                break
                            mset = {lit for lit in s.get_model() if lit > 0}
                            tris_f, flips_f = decode_path(ctx, mset, ev, fv, L)
                            tL = tris_f[-1]
                            found += 1
                            total_synth += 1
                            s.add_clause([(-ev[(e, L)] if e in tL else ev[(e, L)]) for e in interior_edges])

                            if solve_sat_depth(ctx, t0, tL, 5, preserve_happy=False, verify_model=False).sat:
                                continue
                            d_free, rf = exact_parallel_distance_sat(ctx, t0, tL, False, max_depth=L)
                            ge6 += 1
                            total_ge6 += 1
                            if d_free > max_ell:
                                max_ell = d_free
                            rh = solve_sat_depth(ctx, t0, tL, d_free, preserve_happy=True, verify_model=True)
                            if not rh.sat:
                                assert rf.triangulations is not None
                                ce_p = freeze_ce(f"{cname}_{dtag}_{mode}_L{L}_s{si}", pts, t0, tL, d_free, rf.triangulations)
                                print(f"  [!!! COUNTEREXAMPLE !!!] {cname}_{dtag} {mode} L={L} d_free={d_free} -> {ce_p}")
                                return 0
                            if not printed:
                                printed = True
                                assert rh.flips is not None
                                ux_h = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (0, 4)]
                                ax_h = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (2, 4)]
                                xw_h = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (4, 5)]
                                print(
                                    f"  {cname}_{dtag} {mode:10s} L={L:2d} -> EXACT d_free={d_free} (n={ctx.n}) | "
                                    f"P_happy ux={ux_h[:2]} ax={ax_h[:2]} xw={xw_h[:2]}"
                                )
                    if found > 0 and ge6 == 0:
                        pass  # keep log compact
                    elif found > 0:
                        print(f"    -> {cname}_{dtag} {mode} L={L}: synth={found}, exact_d>=6={ge6}, CEs=0")

    print(
        f"\nDisjoint-target conflict synthesis done in {time.time()-t0_wall:.1f}s: "
        f"synth={total_synth}, exact_d>=6={total_ge6}, max_ell*={max_ell}, CEs=0."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
