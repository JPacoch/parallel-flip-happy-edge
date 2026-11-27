#!/usr/bin/env python3
"""Focused single-threaded probe for Triangle-Conflict Serialization (#56):
1. Exact `ax`-Conflict Trap on verifier's Thm 4 rescuing-`p` geometry:
   - Core: u=(0,0), v=(0,1000), a=(-100,500) [reflex: orient(v,a,x) < 0], b=(+400,500),
     x=(-400,100), w=(-500,80) [non-convex (u,a,w,x), strictly convex (b,a,w,x)!],
     rescuing p below ux.
   - Delay pocket below ux (0, 1, or 2 blocking edges in T_0 so Δ(u,x,p) only forms
     after 1-2 rounds, forcing P_happy to flip ux->ap in Round 2 and delaying ax by 1 round!).
   - Critical-path concave double-chain tail attached to (a, w, x) whose waves serialize
     for ell* = 6..10 rounds (and test BOTH full-locked walls and sparse happy locks).
2. Synchronized Twin-Pocket / Gear-Wheel Conflict Traps sharing happy edge h = uv
   (symmetric left/right ax/by conflict gears + tails shifting parity simultaneously).

Exact arbitrary-precision `int` geometry + single-threaded PySAT (Cadical195).
Freezes any hit immediately to artifacts/witness_raw_<ts>_conflict.json.
"""

from __future__ import annotations

import argparse
import json
import random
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


def freeze_ce(name: str, pts: list[Point], t0: frozenset[Edge], t1: frozenset[Edge], ell: int, tris: list[frozenset[Edge]]) -> Path:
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


# ---------------------------------------------------------------------------
# Trap 1: Exact `ax`-Conflict Core + `p`-Delay Pocket + Double-Chain Tail
# ---------------------------------------------------------------------------


def build_ax_conflict_exact_chain(
    delay_k: int,
    tail_m: int,
    rng: random.Random,
    seed_val: int,
) -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """Construct the exact geometric ax-conflict trap:
      0=u=(0,0), 1=v=(0,1000), 2=a=(-100,500), 3=b=(400,500),
      4=x=(-400,100), 5=w=(-500,80), 6=p=(-210,-160)
    Verify:
      - a reflex: orient2d(v, a, x) < 0
      - (u, b, v, a), (u, b, a, x), (b, a, w, x) strictly convex empty!
      - (u, a, w, x) strictly NON-CONVEX!
    Add:
      - `delay_k` (0, 1, or 2) delay vertices `d_1, ...` inside the lower pocket below ux
        (so in T_0, `d_i` sits between `ux` and `p` or blocks `p` via a 1-2 step flip chain!).
      - A concave reflex double-chain tail of `tail_m` pairs extending left/up-left from (a, w)
        so any wave entering through `ax` serializes along the tail!
    """
    u_pt = (0, 0)
    v_pt = (0, 1000)
    a_pt = (-100, 500)
    b_pt = (400, 500)
    x_pt = (-400, 100)
    w_pt = (-500, 80)
    p_pt = (-210, -170)

    raw: list[Point] = [u_pt, v_pt, a_pt, b_pt, x_pt, w_pt, p_pt]

    # Check exact 7-pt core invariants
    assert orient2d(v_pt, a_pt, x_pt) < 0
    assert is_empty_convex_quad_direct(raw, 0, 1, 2, 3)[0]  # (u,v)->(a,b)
    assert is_empty_convex_quad_direct(raw, 0, 2, 3, 4)[0]  # (u,a)->(b,x)
    assert is_empty_convex_quad_direct(raw, 2, 4, 3, 5)[0]  # (a,x)->(b,w)
    assert not is_empty_convex_quad_direct(raw, 2, 4, 0, 5)[0]  # (u,a,w,x) NON-CONVEX!
    assert is_empty_convex_quad_direct(raw, 0, 4, 3, 6)[0]  # (u,x)->(b,p)
    assert is_empty_convex_quad_direct(raw, 0, 4, 2, 6)[0]  # (u,x)->(a,p)

    # Delay vertices below ux: placed strictly BELOW p so a fan/chain from q_1..q_delay
    # crosses (u, p) or (x, p) in T_0 and needs `delay_k` rounds to clear Δ(u, x, p)!
    delay_verts: list[int] = []
    if delay_k >= 1:
        # Place q1 to the lower-left of p, and q2 to the lower-right of p so segment (q1, q2) crosses (u, p) or (x, p)!
        # Better: q1=(-460, -140), q2=(120, -240): segment (x, q2) crosses (u, p)!!
        # Wait: in T_0, if (x, q2) is present, it separates ux from p! Flipping (x, q2) -> (u, p) in Round 0
        # takes 1 round to form Δ(u, x, p) in T_1!
        # For delay_k == 2: add q3=(240, -340) so BOTH (x, q2) and (x, q3) (or a 2-step chain) block (u, p) -> Δ(u, x, p) forms in T_2!
        delay_verts.append(len(raw))
        raw.append((-60, -290))   # q1 (below u & p)
        delay_verts.append(len(raw))
        raw.append((190, -190))   # q2 (right of u, below b)
    if delay_k >= 2:
        delay_verts.append(len(raw))
        raw.append((340, -360))   # q3 (further right-south so 2 edges cross (u, p)!)
        delay_verts.append(len(raw))
        raw.append((-360, -320))  # q4 (south-west)

    # Attach a concave reflex tail extending UP-LEFT from edge (a, w)!
    # Upper chain starts at a=(-100,500) -> t_u1 -> t_u2 -> ... curving concave toward tail interior
    # Lower chain starts at w=(-500,80)  -> t_l1 -> t_l2 -> ... curving concave toward tail interior
    tail_u: list[int] = [2]  # starts at a
    tail_l: list[int] = [5]  # starts at w
    for k in range(1, tail_m + 1):
        # Direction roughly (-1, +0.6) from midpoint (-300, 290)
        # Upper chain goes up-left from a=(-100, 500), bowing slightly DOWN-LEFT (concave from inside tail)
        ux_k = -100 - k * 240
        uy_k = 500 + k * 140 + (k * k) * 28
        tail_u.append(len(raw))
        raw.append((ux_k, uy_k))
        # Lower chain goes up-left from w=(-500, 80), bowing slightly UP-RIGHT (concave from inside tail)
        lx_k = -500 - k * 240
        ly_k = 80 + k * 140 - (k * k) * 28
        tail_l.append(len(raw))
        raw.append((lx_k, ly_k))

    pts = jitter_to_general_position(raw, seed=seed_val, max_jitter=7)
    # Re-verify core invariants after jitter
    if not (
        orient2d(pts[1], pts[2], pts[4]) < 0
        and is_empty_convex_quad_direct(pts, 0, 1, 2, 3)[0]
        and is_empty_convex_quad_direct(pts, 0, 2, 3, 4)[0]
        and is_empty_convex_quad_direct(pts, 2, 4, 3, 5)[0]
        and not is_empty_convex_quad_direct(pts, 2, 4, 0, 5)[0]
        and is_empty_convex_quad_direct(pts, 0, 4, 3, 6)[0]
        and is_empty_convex_quad_direct(pts, 0, 4, 2, 6)[0]
    ):
        return []

    ctx = GeometryContext(pts)
    h = (0, 1)

    # Core T_0 triangles: (0,1,3), (0,1,2), (0,2,4), (2,4,5) -> edges:
    core_t0 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (2, 4), (2, 5), (4, 5)}
    # Tail boundary walls:
    tail_walls = (
        {canon_edge(tail_u[i], tail_u[i + 1]) for i in range(tail_m)}
        | {canon_edge(tail_l[i], tail_l[i + 1]) for i in range(tail_m)}
        | {canon_edge(tail_u[tail_m], tail_l[tail_m])}
    )

    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []

    # Variant 1: Explicit constructive timing path!
    # Start with T_0 having: core_t0 + tail_walls + delay blocking edges crossing (0, 6) [i.e. (u, p)]!
    # Inside tail in T_0: fan from a=tail_u[0] to tail_l[1..m] and tail_l[m] to tail_u[1..m-1],
    # so (a, w) = (2, 5) has triangle (2, 5, tail_l[1]) on the tail side!
    # Notice: as soon as ax=(2,4) flips to bw=(3,5) in Round 2, aw=(2,5) now has b=3 on one side and tail_l[1] on the other!
    t0_tail = (
        {canon_edge(tail_u[0], tail_l[j]) for j in range(1, tail_m + 1)}
        | {canon_edge(tail_u[i], tail_l[tail_m]) for i in range(1, tail_m)}
    )
    t1_tail = (
        {canon_edge(tail_l[0], tail_u[i]) for i in range(1, tail_m + 1)}
        | {canon_edge(tail_l[j], tail_u[tail_m]) for j in range(1, tail_m)}
    )

    # Blocking edges in T_0 that strictly cross (u, p) = (0, 6) or (x, p) = (4, 6) so p is delayed!
    up_e = canon_edge(0, 6)
    xp_e = canon_edge(4, 6)
    block_cands = [
        e
        for e in ctx.all_edges
        if (segments_properly_cross(pts, e, up_e) or segments_properly_cross(pts, e, xp_e))
        and all(not segments_properly_cross(pts, e, ce) for ce in core_t0 | tail_walls | t0_tail)
    ]
    block_cands.sort(key=lambda e: -edge_length_sq(pts, e))

    # Build T_0 with core_t0 + tail_walls + t0_tail + maximal blocking edges across (u, p)/(x, p)!
    forced_t0 = set(core_t0) | tail_walls | t0_tail
    for be in block_cands:
        if all(not segments_properly_cross(pts, be, x) for x in forced_t0):
            forced_t0.add(be)

    by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
    try:
        t0_a = complete_triangulation_with_forced(ctx, forced_t0, edge_order=by_len)
    except Exception:
        return []

    # Target T_1: keep h=(0,1), tail_walls, and outer boundary happy; flip core to {vp=(1,6), vw=(1,5), pw=(5,6)}
    # + reversed tail t1_tail! (If (1,6),(1,5),(5,6) are valid non-crossing with tail_walls & t1_tail!)
    target_core = {h, canon_edge(1, 2), canon_edge(1, 6), canon_edge(1, 5), canon_edge(5, 6)}
    forced_t1 = set(tail_walls) | t1_tail | {h}
    for tc in target_core:
        if all(not segments_properly_cross(pts, tc, x) for x in forced_t1):
            forced_t1.add(tc)
    try:
        t1_a = complete_triangulation_with_forced(ctx, forced_t1, forbidden_edges=t0_a - {h} - tail_walls, edge_order=by_len)
        if t0_a != t1_a and ((t0_a & t1_a) - ctx.hull_edges):
            out.append((f"ax_trap_d{delay_k}_tm{tail_m}_explicit", pts, t0_a, t1_a))
    except Exception:
        pass

    # Variant 2: Keep ONLY h=(0,1) + tail_walls happy, maximize crossings from t0_a!
    forced_h_wall = ({h} | tail_walls) - ctx.hull_edges
    try:
        _, t1_b = build_max_crossing_pair(ctx, forced_h_wall, rng, t0_init=t0_a, restarts=8)
        if t0_a != t1_b and ((t0_a & t1_b) - ctx.hull_edges):
            out.append((f"ax_trap_d{delay_k}_tm{tail_m}_maxcross", pts, t0_a, t1_b))
    except Exception:
        pass

    # Variant 3: Sparse happy (ONLY h=(0,1) + 1 tail wall edge locked!), maximize crossings from t0_a!
    try:
        _, t1_c = build_max_crossing_pair(ctx, {h}, rng, t0_init=t0_a, restarts=8)
        if t0_a != t1_c and ((t0_a & t1_c) - ctx.hull_edges):
            out.append((f"ax_trap_d{delay_k}_tm{tail_m}_honly", pts, t0_a, t1_c))
    except Exception:
        pass

    return out


# ---------------------------------------------------------------------------
# Trap 2: Synchronized Twin-Pocket / Gear-Wheel Conflict Traps
# ---------------------------------------------------------------------------


def build_twin_gear_conflict_traps(
    num_variants: int,
    rng: random.Random,
) -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """Symmetric & asymmetric twin-pocket gear-wheels sharing central happy edge h = uv:
    BOTH sides (left & right of uv) carry an ax-conflict / by-conflict reflex tooth +
    rescuing vertex (p_L, p_R) + delayed pockets + opposing outer reflex tails, so breaking
    h = uv shifts triangle-conflict parity on BOTH sides simultaneously!"""
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    for idx in range(num_variants):
        # Symmetric 10-pt twin-gear core:
        # 0=u=(0,0), 1=v=(0,1000)
        # 2=a=(-xa, ya), 3=b=(+xb, yb) [both reflex!]
        # 4=x=(-xx, yx), 5=y=(+xy, yy)
        # 6=wL (across ax, making (u,a,wL,x) non-convex & (b,a,wL,x) convex!)
        # 7=wR (across by, making (v,b,wR,y) non-convex & (a,b,wR,y) convex!)
        # 8=pL (below ux, rescuing left!), 9=pR (above vy, rescuing right!)
        xa = rng.randint(90, 140)
        xb = rng.randint(90, 140)
        ya = rng.randint(520, 620)
        yb = rng.randint(380, 480)
        raw: list[Point] = [
            (0, 0),                    # 0: u
            (0, 1000),                 # 1: v
            (-xa, ya),                 # 2: a
            (xb, yb),                  # 3: b
            (-400, 110),               # 4: x
            (400, 890),                # 5: y
            (-510, 85),                # 6: wL (non-convex with u, convex with b!)
            (510, 915),                # 7: wR (non-convex with v, convex with a!)
            (-210, -170),              # 8: pL
            (210, 1170),               # 9: pR
        ]
        # Add delay pocket vertices for pL and pR + short reflex gear wings on left & right!
        n_wing = 2 if (idx % 2 == 0) else 3
        # Delay vertices below pL and above pR
        raw.append((160, -210))
        raw.append((-160, 1210))
        for k in range(1, n_wing + 1):
            raw.append((-510 - k * 210, 260 + k * 190 + k * k * 25))
            raw.append((-510 - k * 200, 80 - k * 140 - k * k * 20))
            raw.append((510 + k * 210, 740 - k * 190 - k * k * 25))
            raw.append((510 + k * 200, 920 + k * 140 + k * k * 20))

        try:
            pts = jitter_to_general_position(raw, seed=25000 + idx, max_jitter=11)
        except Exception:
            continue
        if not (
            orient2d(pts[1], pts[2], pts[4]) < 0
            and orient2d(pts[0], pts[3], pts[5]) < 0
            and is_empty_convex_quad_direct(pts, 0, 1, 2, 3)[0]
            and is_empty_convex_quad_direct(pts, 0, 2, 3, 4)[0]
            and is_empty_convex_quad_direct(pts, 1, 3, 2, 5)[0]
            and is_empty_convex_quad_direct(pts, 2, 4, 3, 6)[0]
            and not is_empty_convex_quad_direct(pts, 2, 4, 0, 6)[0]
            and is_empty_convex_quad_direct(pts, 3, 5, 2, 7)[0]
            and not is_empty_convex_quad_direct(pts, 3, 5, 1, 7)[0]
        ):
            continue

        ctx = GeometryContext(pts)
        h = (0, 1)
        # Force twin core in T_0 + blocking edges across (u, pL) and (v, pR)!
        core_t0 = {
            (0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
            (0, 4), (2, 4), (2, 6), (4, 6),
            (1, 5), (3, 5), (3, 7), (5, 7),
        }
        upL, vpR = canon_edge(0, 8), canon_edge(1, 9)
        for e in sorted(ctx.all_edges, key=lambda e: -edge_length_sq(pts, e)):
            if (segments_properly_cross(pts, e, upL) or segments_properly_cross(pts, e, vpR)) and all(
                not segments_properly_cross(pts, e, x) for x in core_t0
            ):
                core_t0.add(e)
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        try:
            t0 = complete_triangulation_with_forced(ctx, core_t0, edge_order=by_len)
            # Lock h + optionally 2 outer gear-housing edges
            forced_h = {h}
            _, t1 = build_max_crossing_pair(ctx, forced_h, rng, t0_init=t0, restarts=10)
            if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
                out.append((f"twin_gear_w{n_wing}_n{ctx.n}_i{idx}", pts, t0, t1))
        except Exception:
            continue

    return out


# ---------------------------------------------------------------------------
# Direct Path-Driven Conflict Probe (force exact F_0, F_1, F_2: {ux->bp, ax->bw}!)
# ---------------------------------------------------------------------------


def probe_forced_f2_simultaneous_ax_conflict() -> list[dict]:
    """Directly ask PySAT on our exact ax-conflict geometry (n = 11..15):
    Force a length-L (L = 6, 7, 8) path where:
      F_0: uv -> ab
      F_1: ua -> bx
      F_2: ux -> bp AND ax -> bw SIMULTANEOUSLY!
      h = uv absent in T_1..T_{L-1}, restored in F_{L-1},
    and test whether ANY resulting (T_0, T_L) breaks Conjecture 3 - and inspect
    EXACTLY how P_happy handles the `ax` edge when SAT_happy(ell*) is SAT!"""
    from pysat.solvers import Solver
    from verify_independent import build_cnf

    rng = random.Random(202656)
    reports: list[dict] = []
    # Build several delay/tail combinations and sample targets via SAT-guided path generation
    for delay_k in (0, 1, 2):
        for tail_m in (2, 3, 4):
            insts = build_ax_conflict_exact_chain(delay_k, tail_m, rng, seed_val=26000 + delay_k * 10 + tail_m)
            for name, pts, t0, t1 in insts:
                ctx = GeometryContext(pts)
                # Fast check: ell* >= 6?
                if solve_sat_depth(ctx, t0, t1, 5, preserve_happy=False, verify_model=False).sat:
                    d_free, _ = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=5)
                    reports.append({"name": name, "n": ctx.n, "ell": d_free, "skipped_le5": True})
                    continue

                d_free, rf = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=13)
                rh = solve_sat_depth(ctx, t0, t1, d_free, preserve_happy=True, verify_model=True)
                if not rh.sat:
                    assert rf.triangulations is not None
                    ce_p = freeze_ce(name, pts, t0, t1, d_free, rf.triangulations)
                    print(f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} d_free={d_free} -> FROZEN TO {ce_p}")
                    reports.append({"name": name, "n": ctx.n, "ell": d_free, "ce": str(ce_p)})
                    return reports

                # Check if SAT_free(d_free) CAN execute the exact ax-conflict triple:
                # F_0: uv->ab, F_1: ua->bx, F_2: {ux->bp, ax->bw}!
                cf, ev, fv, _ = build_cnf(ctx, t0, t1, d_free, preserve_happy=False)
                fi_uv = ctx.flip_lookup.get(((0, 1), (2, 3)))
                fi_ua = ctx.flip_lookup.get(((0, 2), (3, 4)))
                fi_ux = ctx.flip_lookup.get(((0, 4), (3, 6)))
                fi_ax = ctx.flip_lookup.get(((2, 4), (3, 5)))
                can_sim_f2 = False
                if None not in (fi_uv, fi_ua, fi_ux, fi_ax):
                    assumps = [
                        fv[(fi_uv, 0)],
                        fv[(fi_ua, 1)],
                        fv[(fi_ux, 2)],
                        fv[(fi_ax, 2)],
                        -ev[((0, 1), 1)], -ev[((0, 1), 2)], -ev[((0, 1), 3)], -ev[((0, 1), 4)], -ev[((0, 1), 5)],
                    ]
                    with Solver(name="cadical195", bootstrap_with=cf) as sf:
                        can_sim_f2 = sf.solve(assumptions=assumps)

                # Diagnose WHICH round P_happy flips ux=(0,4) and ax=(2,4)!
                assert rh.flips is not None
                ux_rnd = [r for r, rnd in enumerate(rh.flips) if any(oe == (0, 4) for oe, _ in rnd)]
                ax_rnd = [r for r, rnd in enumerate(rh.flips) if any(oe == (2, 4) for oe, _ in rnd)]
                ax_new = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (2, 4)]
                ux_new = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (0, 4)]

                print(
                    f"  {name:32s} n={ctx.n:2d} ell*={d_free:2d} sim_F2_ax_bp={str(can_sim_f2):5s} | "
                    f"P_happy ux={ux_new[:2]} ax={ax_new[:2]}"
                )
                reports.append(
                    {
                        "name": name,
                        "n": ctx.n,
                        "ell": d_free,
                        "can_sim_f2": can_sim_f2,
                        "happy_ux": ux_new,
                        "happy_ax": ax_new,
                        "ce": None,
                    }
                )
    return reports


def main() -> int:
    t_start = time.time()
    print("=== PART 1: Exact `ax`-Conflict Serialization Trap (delay_k=0..2, tail_m=2..4) ===")
    reps1 = probe_forced_f2_simultaneous_ax_conflict()
    if any(r.get("ce") for r in reps1):
        return 0

    print("\n=== PART 2: Synchronized Twin-Pocket / Gear-Wheel Conflict Traps ===")
    rng = random.Random(202657)
    gears = build_twin_gear_conflict_traps(24, rng)
    gear_ge6 = 0
    gear_sim_both = 0
    for name, pts, t0, t1 in gears:
        ctx = GeometryContext(pts)
        if solve_sat_depth(ctx, t0, t1, 5, preserve_happy=False, verify_model=False).sat:
            continue
        d_free, rf = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=12)
        gear_ge6 += 1
        rh = solve_sat_depth(ctx, t0, t1, d_free, preserve_happy=True, verify_model=True)
        if not rh.sat:
            assert rf.triangulations is not None
            ce_p = freeze_ce(name, pts, t0, t1, d_free, rf.triangulations)
            print(f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} d_free={d_free} -> FROZEN TO {ce_p}")
            return 0

        # Check if SAT_free(d_free) can simultaneously flip ax->bwL AND by->awR in Round 2!
        from pysat.solvers import Solver
        from verify_independent import build_cnf
        cf, ev, fv, _ = build_cnf(ctx, t0, t1, d_free, preserve_happy=False)
        fi_uv = ctx.flip_lookup.get(((0, 1), (2, 3)))
        fi_ua = ctx.flip_lookup.get(((0, 2), (3, 4)))
        fi_vb = ctx.flip_lookup.get(((1, 3), (2, 5)))
        fi_ax = ctx.flip_lookup.get(((2, 4), (3, 6)))
        fi_by = ctx.flip_lookup.get(((3, 5), (2, 7)))
        can_both = False
        if None not in (fi_uv, fi_ua, fi_vb, fi_ax, fi_by):
            with Solver(name="cadical195", bootstrap_with=cf) as sf:
                can_both = sf.solve(
                    assumptions=[fv[(fi_uv, 0)], fv[(fi_ua, 1)], fv[(fi_vb, 1)], fv[(fi_ax, 2)], fv[(fi_by, 2)]]
                )
        if can_both:
            gear_sim_both += 1
        assert rh.flips is not None
        ax_r = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (2, 4)]
        by_r = [(r, ne) for r, rnd in enumerate(rh.flips) for oe, ne in rnd if oe == (3, 5)]
        print(f"  {name:26s} n={ctx.n:2d} ell*={d_free:2d} sim_F2_both={str(can_both):5s} | P_happy ax={ax_r[:2]} by={by_r[:2]}")

    print(
        f"\nConflict-trap probe done in {time.time()-t_start:.1f}s: "
        f"ax_trap_tested={len(reps1)} (ell>=6: {sum(1 for r in reps1 if not r.get('skipped_le5'))}, "
        f"sim_F2_ax_bp={sum(1 for r in reps1 if r.get('can_sim_f2'))}), "
        f"twin_gears={len(gears)} (ell>=6: {gear_ge6}, sim_F2_both={gear_sim_both}), CEs=0."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
