#!/usr/bin/env python3
"""SAT-guided path synthesis probe for Triangle-Conflict Serialization (#56):
Tests the exact 8-pt locked-`xw` geometry:
  0=u=(0,0), 1=v=(0,1000), 2=a=(-100,500), 3=b=(400,500),
  4=x=(-400,100), 5=w=(-500,80), 6=p=(-210,-170), 7=t1=(-550,40)
where:
  - (u, a, w, x) and (p, a, w, x) are BOTH strictly NON-CONVEX!
  - (a, w, t1, x), (v, w, t1, x), (u, w, t1, x), (p, w, t1, x) are ALL strictly NON-CONVEX!
  - (b, a, w, x) and (b, w, t1, x) are BOTH strictly CONVEX!
So NO vertex on the left side of uv can flip `ax` or `xw` directly in T_0!

We attach a `t2, t3, ...` pocket below `(x, t1)` / `(w, t1)` (plus optional `p`-delay
vertices below `ux` and optional upper/right vertices), and use single-threaded PySAT
to DIRECTLY SYNTHESIZE length-L (L=6..9) `P_free` paths executing:
  F_0: uv -> ab
  F_1: ua -> bx
  F_2: ux -> bp  AND  ax -> bw  (SIMULTANEOUS!)
  F_3: xw -> b t1  (optional / forced!)
  uv absent in T_1..T_{L-1}, restored in F_{L-1} -> T_L!
Then for each synthesized target T_L, compute exact d_free and test SAT_happy(d_free),
printing full P_free vs P_happy flip traces to expose any happy escape route.
"""

from __future__ import annotations

import json
import random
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


def freeze_ce(
    name: str,
    pts: list[Point],
    t0: frozenset[Edge],
    t1: frozenset[Edge],
    ell: int,
    tris: list[frozenset[Edge]],
) -> Path:
    out = Path(f"artifacts/witness_raw_{int(time.time())}_conflict.json")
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


def build_free_path_synth_cnf(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    L: int,
    forced_flips: list[tuple[int, Edge, Edge]],
    absent_edges_at: list[tuple[int, Edge]],
    present_edges_at: list[tuple[int, Edge]],
    target_happy_edges: set[Edge],
) -> tuple[list[list[int]], dict[tuple[Edge, int], int], dict[tuple[int, int], int]]:
    """Build CNF for a valid length-L parallel flip sequence starting at t0,
    with FREE target T_L (constrained to preserve target_happy_edges and any
    present/absent edge constraints and forced flips)."""
    interior_edges = [e for e in ctx.all_edges if e not in ctx.hull_edges]
    interior_set = set(interior_edges)
    # Build triangle-conflict adjacency between flips
    tri_to_flips: dict[tuple[int, int, int], list[int]] = {}
    for fi, fl in enumerate(ctx.flips):
        for tri in fl.old_triangles:
            tri_to_flips.setdefault(tri, []).append(fi)
    flip_conflicts: list[set[int]] = [set() for _ in range(len(ctx.flips))]
    for flist in tri_to_flips.values():
        for a in flist:
            for b in flist:
                if a != b:
                    flip_conflicts[a].add(b)

    clauses: list[list[int]] = []
    nxt = 1
    ev: dict[tuple[Edge, int], int] = {}
    for t in range(L + 1):
        for e in interior_edges:
            ev[(e, t)] = nxt
            nxt += 1
    fv: dict[tuple[int, int], int] = {}
    for t in range(L):
        for fi in range(len(ctx.flips)):
            fv[(fi, t)] = nxt
            nxt += 1

    # Boundary T_0
    for e in interior_edges:
        clauses.append([ev[(e, 0)]] if e in t0 else [-ev[(e, 0)]])

    # Target T_L must keep target_happy_edges present
    for e in target_happy_edges:
        if e in interior_set:
            clauses.append([ev[(e, L)]])

    # Clauses 1-5 for all steps t = 0..L-1
    for t in range(L):
        for fi, fl in enumerate(ctx.flips):
            fvar = fv[(fi, t)]
            clauses.append([-fvar, ev[(fl.old_edge, t)]])
            for be in fl.boundary_edges:
                if be in interior_set:
                    clauses.append([-fvar, ev[(be, t)]])
            clauses.append([-fvar, -ev[(fl.old_edge, t + 1)]])
            clauses.append([-fvar, ev[(fl.new_edge, t + 1)]])
            for fj in flip_conflicts[fi]:
                if fj > fi:
                    clauses.append([-fvar, -fv[(fj, t)]])
        for e in interior_edges:
            et = ev[(e, t)]
            et1 = ev[(e, t + 1)]
            out_lits = [fv[(fi, t)] for fi in ctx.flips_removing[e]]
            in_lits = [fv[(fi, t)] for fi in ctx.flips_adding[e]]
            clauses.append([-et, et1] + out_lits)
            clauses.append([et, -et1] + in_lits)

    # Extra synthesis constraints
    for step, oe, ne in forced_flips:
        fi = ctx.flip_lookup.get((oe, ne))
        if fi is None:
            return [[1], [-1]], ev, fv
        clauses.append([fv[(fi, step)]])
    for step, e in absent_edges_at:
        if e in interior_set:
            clauses.append([-ev[(e, step)]])
    for step, e in present_edges_at:
        if e in interior_set:
            clauses.append([ev[(e, step)]])

    return clauses, ev, fv


def decode_path(
    ctx: GeometryContext,
    model_set: set[int],
    ev: dict[tuple[Edge, int], int],
    fv: dict[tuple[int, int], int],
    L: int,
) -> tuple[list[frozenset[Edge]], list[list[tuple[Edge, Edge]]]]:
    interior_edges = [e for e in ctx.all_edges if e not in ctx.hull_edges]
    tris: list[frozenset[Edge]] = []
    for t in range(L + 1):
        es = set(ctx.hull_edges)
        for e in interior_edges:
            if ev[(e, t)] in model_set:
                es.add(e)
        tris.append(frozenset(es))
    flips: list[list[tuple[Edge, Edge]]] = []
    for t in range(L):
        rnd = []
        for fi, fl in enumerate(ctx.flips):
            if fv[(fi, t)] in model_set:
                rnd.append((fl.old_edge, fl.new_edge))
        flips.append(rnd)
    return tris, flips


def make_locked_xw_configs() -> list[tuple[str, list[Point], set[Edge], set[Edge]]]:
    """Build exact point configurations around the locked-xw core + diverse pockets."""
    # Core 8 points:
    # 0=u, 1=v, 2=a, 3=b, 4=x, 5=w, 6=p, 7=t1
    base8: list[Point] = [
        (0, 0),        # 0: u
        (0, 1000),     # 1: v
        (-100, 500),   # 2: a
        (400, 500),    # 3: b
        (-400, 100),   # 4: x
        (-500, 80),    # 5: w
        (-210, -170),  # 6: p
        (-550, 40),    # 7: t1
    ]
    # Verify ALL locked-xw geometric invariants!
    assert orient2d(base8[1], base8[2], base8[4]) < 0  # a reflex
    assert is_empty_convex_quad_direct(base8, 0, 1, 2, 3)[0]  # uv->ab
    assert is_empty_convex_quad_direct(base8, 0, 2, 3, 4)[0]  # ua->bx
    assert is_empty_convex_quad_direct(base8, 2, 4, 3, 5)[0]  # ax->bw
    assert is_empty_convex_quad_direct(base8, 0, 4, 3, 6)[0]  # ux->bp
    assert is_empty_convex_quad_direct(base8, 0, 4, 2, 6)[0]  # ux->ap
    assert not is_empty_convex_quad_direct(base8, 2, 4, 0, 5)[0]  # (u,a,w,x) NON-CONVEX
    assert not is_empty_convex_quad_direct(base8, 2, 4, 6, 5)[0]  # (p,a,w,x) NON-CONVEX
    assert is_empty_convex_quad_direct(base8, 4, 5, 3, 7)[0]      # (b,w,t1,x) CONVEX!
    assert not is_empty_convex_quad_direct(base8, 4, 5, 2, 7)[0]  # (a,w,t1,x) NON-CONVEX!
    assert not is_empty_convex_quad_direct(base8, 4, 5, 1, 7)[0]  # (v,w,t1,x) NON-CONVEX!
    assert not is_empty_convex_quad_direct(base8, 4, 5, 0, 7)[0]  # (u,w,t1,x) NON-CONVEX!
    assert not is_empty_convex_quad_direct(base8, 4, 5, 6, 7)[0]  # (p,w,t1,x) NON-CONVEX!

    core_t0 = {
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
        (0, 4), (2, 4), (2, 5), (4, 5),
        (4, 7), (5, 7),
    }

    configs: list[tuple[str, list[Point], set[Edge], set[Edge]]] = []

    # Config A: 8-pt core + t2=(-470,-100) [so (a,t2) crosses xw!] + t3=(-610,-80) + right cap r1=(650,900), r2=(650,100)
    raw_a = list(base8) + [(-470, -100), (-610, -80), (650, 900), (650, 100)]
    pts_a = jitter_to_general_position(raw_a, seed=31001, max_jitter=5)
    configs.append(("locked_xw_A_h_only", pts_a, set(core_t0), {(0, 1)}))
    configs.append(("locked_xw_A_h_aw", pts_a, set(core_t0), {(0, 1), (2, 5)}))

    # Config B: Add p-delay pocket below ux (q1=(180,-210), q2=(-50,-320)) + t2, t3 + upper reflex wing above aw!
    raw_b = list(base8) + [
        (-470, -100),   # 8: t2
        (-610, -90),    # 9: t3
        (180, -210),    # 10: q1 (blocks u-p!)
        (-50, -320),    # 11: q2
        (-360, 560),    # 12: c1 above aw
        (650, 880),     # 13: r1
    ]
    pts_b = jitter_to_general_position(raw_b, seed=31002, max_jitter=5)
    configs.append(("locked_xw_B_delay_h_aw", pts_b, set(core_t0), {(0, 1), (2, 5)}))
    configs.append(("locked_xw_B_delay_h_only", pts_b, set(core_t0), {(0, 1)}))

    # Config C: Deep cascading locked-xw pocket: t1=(-550,40), t2=(-600,-20), t3=(-640,-100), t4=(-480,-140),
    # plus delay q1=(180,-210), q2=(320,-340), plus right-side wing r1=(550,700), r2=(550,250)!
    raw_c = list(base8) + [
        (-600, -15),    # 8: t2 (extends ray b->w slightly below t1!)
        (-650, -95),    # 9: t3
        (-480, -140),   # 10: t4
        (180, -210),    # 11: q1
        (320, -340),    # 12: q2
        (580, 720),     # 13: r1
        (580, 260),     # 14: r2
    ]
    pts_c = jitter_to_general_position(raw_c, seed=31003, max_jitter=5)
    configs.append(("locked_xw_C_deep_h_aw", pts_c, set(core_t0), {(0, 1), (2, 5)}))
    configs.append(("locked_xw_C_deep_h_only", pts_c, set(core_t0), {(0, 1)}))

    # Config D: Twin-sided locked-xw/yz (symmetric 12-pt core + 4 pocket vertices = 16 pts!)
    raw_d: list[Point] = [
        (0, 0),        # 0: u
        (0, 1000),     # 1: v
        (-100, 540),   # 2: a
        (100, 460),    # 3: b
        (-400, 110),   # 4: x
        (-500, 90),    # 5: wL
        (-210, -170),  # 6: pL
        (-550, 50),    # 7: t1L
        (400, 890),    # 8: y
        (500, 910),    # 9: wR
        (210, 1170),   # 10: pR
        (550, 950),    # 11: t1R
        (-470, -100),  # 12: t2L
        (470, 1100),   # 13: t2R
    ]
    pts_d = jitter_to_general_position(raw_d, seed=31004, max_jitter=5)
    core_d = set(core_t0) | {(1, 8), (3, 8), (3, 9), (8, 9), (8, 11), (9, 11)}
    configs.append(("locked_xw_D_twin_h_aw_bw", pts_d, core_d, {(0, 1), (2, 5), (3, 9)}))
    configs.append(("locked_xw_D_twin_h_only", pts_d, core_d, {(0, 1)}))

    return configs


def run_synth_probe() -> int:
    t_start = time.time()
    configs = make_locked_xw_configs()
    total_synth = 0
    total_exact_ge6 = 0
    best_escape_notes: list[str] = []

    for cname, pts, core_t0, target_happy in configs:
        ctx = GeometryContext(pts)
        # Re-check core flips exist
        f_uv = ctx.flip_lookup.get(((0, 1), (2, 3)))
        f_ua = ctx.flip_lookup.get(((0, 2), (3, 4)))
        f_ux = ctx.flip_lookup.get(((0, 4), (3, 6)))
        f_ax = ctx.flip_lookup.get(((2, 4), (3, 5)))
        f_xw = ctx.flip_lookup.get(((4, 5), (3, 7)))
        if None in (f_uv, f_ua, f_ux, f_ax, f_xw):
            print(f"[SKIP] {cname}: missing core flip ({f_uv},{f_ua},{f_ux},{f_ax},{f_xw})")
            continue

        # Build two T_0s:
        #   delay0: core_t0 + {(0, 6), (4, 6)} [so Δ(u,x,p) is already in T_0]
        #   delay1: core_t0 + 1 shortest edge crossing (0, 6) [1-round delay on Δ(u,x,p)]
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        t0_variants: list[tuple[str, frozenset[Edge]]] = []

        # delay0
        f0 = set(core_t0) | {(0, 6), (4, 6)}
        if all(
            not segments_properly_cross(pts, e1, e2)
            for e1 in {(0, 6), (4, 6)}
            for e2 in core_t0
        ):
            t0_variants.append(("d0", complete_triangulation_with_forced(ctx, f0, edge_order=by_len)))

        # delay1: find a single edge e_blk crossing (0, 6) that can flip to (0, 6) or clear in 1 round!
        for e_blk in by_len:
            if segments_properly_cross(pts, e_blk, (0, 6)) and all(
                not segments_properly_cross(pts, e_blk, x) for x in core_t0 | {(4, 6)}
            ):
                f1 = set(core_t0) | {(4, 6), e_blk}
                try:
                    t0_variants.append(("d1", complete_triangulation_with_forced(ctx, f1, edge_order=by_len)))
                    break
                except Exception:
                    pass

        interior_edges = [e for e in ctx.all_edges if e not in ctx.hull_edges]
        for dtag, t0 in t0_variants:
            cross_up = [e for e in t0 if segments_properly_cross(pts, e, (0, 6))]
            print(f"\n=== {cname}_{dtag} (n={ctx.n}, |int|={len(interior_edges)}, cross_up={len(cross_up)}) ===")

            # Test BOTH: modeA = F_0..F_2 simultaneous + F_3: xw->b t1 (no absent ax/xw restriction first, then with absent ax/xw!)
            for mode_name, use_f3, abs_ax_xw in [
                ("simF2_free_end", False, False),
                ("simF2_F3xw", True, False),
                ("simF2_F3xw_absAXW", True, True),
            ]:
                for L in (6, 7, 8, 9):
                    forced_flips = [
                        (0, (0, 1), (2, 3)),  # F_0: uv -> ab
                        (1, (0, 2), (3, 4)),  # F_1: ua -> bx
                        (2, (0, 4), (3, 6)),  # F_2: ux -> bp
                        (2, (2, 4), (3, 5)),  # F_2: ax -> bw (SIMULTANEOUS!)
                    ]
                    if use_f3:
                        forced_flips.append((3, (4, 5), (3, 7)))  # F_3: xw -> b t1 (LOCKED!)
                    absent_at = [(t, (0, 1)) for t in range(1, L)]
                    if abs_ax_xw:
                        absent_at += [(L, (2, 4)), (L, (4, 5))]
                    present_at: list[tuple[int, Edge]] = [(L, (0, 1))]
                    clauses, ev, fv = build_free_path_synth_cnf(
                        ctx, t0, L, forced_flips, absent_at, present_at, target_happy
                    )

                    found_L = 0
                    exact_L = 0
                    shown_trace = False
                    with Solver(name="cadical195", bootstrap_with=clauses) as s:
                        for sample_idx in range(15):
                            if not s.solve():
                                break
                            model = s.get_model()
                            assert model is not None
                            mset = {lit for lit in model if lit > 0}
                            tris_f, flips_f = decode_path(ctx, mset, ev, fv, L)
                            tL = tris_f[-1]
                            found_L += 1
                            total_synth += 1

                            block = [
                                (-ev[(e, L)] if e in tL else ev[(e, L)])
                                for e in interior_edges
                            ]
                            s.add_clause(block)

                            if solve_sat_depth(ctx, t0, tL, 5, preserve_happy=False, verify_model=False).sat:
                                continue
                            d_free, rf = exact_parallel_distance_sat(ctx, t0, tL, False, max_depth=L)
                            exact_L += 1
                            total_exact_ge6 += 1

                            rh = solve_sat_depth(ctx, t0, tL, d_free, preserve_happy=True, verify_model=True)
                            if not rh.sat:
                                assert rf.triangulations is not None
                                ce_p = freeze_ce(f"{cname}_{dtag}_{mode_name}_L{L}_s{sample_idx}", pts, t0, tL, d_free, rf.triangulations)
                                print(f"  [!!! COUNTEREXAMPLE !!!] {cname}_{dtag} {mode_name} L={L} d_free={d_free} -> {ce_p}")
                                return 0

                            if not shown_trace:
                                shown_trace = True
                                assert rh.flips is not None
                                ax_h = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (2, 4)]
                                xw_h = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (4, 5)]
                                ux_h = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (0, 4)]
                                print(
                                    f"  [{mode_name} L={L}] d_free={d_free} | P_happy ux={ux_h} ax={ax_h} xw={xw_h}"
                                )
                                if d_free == L and use_f3:
                                    print("    P_free:")
                                    for r, rnd in enumerate(flips_f):
                                        print(f"      F_{r}: {rnd}")
                                    print("    P_happy:")
                                    for r, rnd in enumerate(rh.flips):
                                        print(f"      H_{r}: {rnd}")
                    if found_L > 0:
                        print(f"  [{mode_name} L={L}] synth={found_L}, exact_d>=6={exact_L}, CEs=0")

    print(
        f"\nSAT-guided conflict synthesis done in {time.time()-t_start:.1f}s: "
        f"total_synth={total_synth}, total_exact_ge6={total_exact_ge6}, CEs=0."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_synth_probe())
