#!/usr/bin/env python3
"""Focused single-threaded surgical attack on 3-wing triple-chain pseudotriangles (#29):
1. Multi-vertex simultaneous deformation (optimizing all 2n coordinates to kill Q_kill
   while preserving T0, T_target, hull, and all flip quads of a Q_kill-avoiding P_free;
   iterating if SAT_happy finds an alternate path!).
2. Systematic asymmetric parametric 3-wing sweep (m = 4..7, asymmetric chain curvatures,
   shifted pinch vertices, varying bay & happy-edge locks) scoring exact `crit_nontriv`
   and UNSAT-core hitlist size `|Core|`.

Exact arbitrary-precision `int` geometry for all validation/SAT/export.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from pathlib import Path
from typing import Sequence

import numpy as np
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
    parse_edges,
    parse_points,
    segments_properly_cross,
    solve_sat_depth,
)
from seeds import (
    build_max_crossing_pair,
    edge_length_sq,
    jitter_to_general_position,
    make_seed_record,
)
from quad_blocker import ccw_triangles_of, extract_used_quads


# ---------------------------------------------------------------------------
# Exact Backbone & UNSAT-Core Diagnostics
# ---------------------------------------------------------------------------


def analyze_crit_and_core(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t1: frozenset[Edge],
    ell: int,
) -> tuple[bool, list[int], list[tuple[int, list[list[tuple[Edge, Edge]]]]], int | None]:
    """Check SAT_happy(ell) and compute:
    - is_ce: True iff SAT_happy(ell) is UNSAT
    - crit_nontriv_idxs: flip indices Q (not direct t0->t1) forced in SAT_happy(ell)
      yet avoidable in SAT_free(ell)
    - free_avoid_witnesses: [(fi, flips_f)] for each fi in crit_nontriv_idxs
    - min_core_size: smallest UNSAT core size |Core| (or None if SAT_happy works within Q_free)
    """
    ch, _, fvh, _ = build_cnf(ctx, t0, t1, ell, preserve_happy=True)
    cf, _, fvf, _ = build_cnf(ctx, t0, t1, ell, preserve_happy=False)

    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=ch) as sh:
        if not sh.solve():
            return True, [], [], 0
        mh = {l for l in sh.get_model() if l > 0}
        used_h = sorted({fi for st in range(ell) for fi in range(len(ctx.flips)) if fvh[(fi, st)] in mh})
        bb_h = [fi for fi in used_h if not sh.solve(assumptions=[-fvh[(fi, st)] for st in range(ell)])]

    crit_idxs: list[int] = []
    avoid_list: list[tuple[int, list[list[tuple[Edge, Edge]]]]] = []
    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=cf) as sf:
        for fi in bb_h:
            fl = ctx.flips[fi]
            if fl.old_edge in t0 and fl.new_edge in t1:
                continue
            if sf.solve(assumptions=[-fvf[(fi, st)] for st in range(ell)]):
                crit_idxs.append(fi)
                mf = {l for l in sf.get_model() if l > 0}
                flips_f = [
                    [
                        (ctx.flips[j].old_edge, ctx.flips[j].new_edge)
                        for j in range(len(ctx.flips))
                        if fvf[(j, st)] in mf
                    ]
                    for st in range(ell)
                ]
                avoid_list.append((fi, flips_f))

    if crit_idxs:
        return False, crit_idxs, avoid_list, 1

    # Also check UNSAT core against natural P_free (if no size-1 crit quad)
    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=cf) as sf:
        if not sf.solve():
            return False, [], [], None
        mf = {l for l in sf.get_model() if l > 0}
        q_free_idxs = {fi for st in range(ell) for fi in range(len(ctx.flips)) if fvf[(fi, st)] in mf}

    # Build indicator var used_q for undirected quads outside q_free_idxs
    ch2, _, fvh2, nv = build_cnf(ctx, t0, t1, ell, preserve_happy=True)
    next_v = nv + 1
    outside_quads: dict[tuple[Edge, Edge], list[int]] = {}
    for fi, fl in enumerate(ctx.flips):
        if fi in q_free_idxs:
            continue
        key = (fl.old_edge, fl.new_edge) if fl.old_edge < fl.new_edge else (fl.new_edge, fl.old_edge)
        outside_quads.setdefault(key, []).append(fi)

    ind_vars: list[int] = []
    for fis in outside_quads.values():
        uv = next_v
        next_v += 1
        ind_vars.append(uv)
        for fi in fis:
            for st in range(ell):
                ch2.append([-fvh2[(fi, st)], uv])

    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=ch2) as sh2:
        assumps = [-uv for uv in ind_vars]
        if sh2.solve(assumptions=assumps):
            return False, [], [], None
        core = sh2.get_core()
        core_sz = len(core) if core is not None else len(assumps)
    return False, [], [], core_sz


# ---------------------------------------------------------------------------
# Multi-Vertex Simultaneous Deformation to Kill Q_kill
# ---------------------------------------------------------------------------


def _orient_f(X: np.ndarray, a: int, b: int, c: int) -> float:
    return float(
        (X[b, 0] - X[a, 0]) * (X[c, 1] - X[a, 1]) - (X[b, 1] - X[a, 1]) * (X[c, 0] - X[a, 0])
    )


def _orient_grad(X: np.ndarray, a: int, b: int, c: int) -> tuple[tuple[float, float], tuple[float, float], tuple[float, float]]:
    # o = (xb - xa)*(yc - ya) - (yb - ya)*(xc - xa)
    dxa = X[b, 1] - X[c, 1]
    dya = X[c, 0] - X[b, 0]
    dxb = X[c, 1] - X[a, 1]
    dyb = X[a, 0] - X[c, 0]
    dxc = X[a, 1] - X[b, 1]
    dyc = X[b, 0] - X[a, 0]
    return (dxa, dya), (dxb, dyb), (dxc, dyc)


def deform_multi_vertex_kill_quad(
    pts: list[Point],
    t0: frozenset[Edge],
    t1: frozenset[Edge],
    t0_tris: list[tuple[int, int, int]],
    t1_tris: list[tuple[int, int, int]],
    hull_ccw: list[int],
    keep_quads: set[tuple[Edge, Edge]],
    kill_quad: tuple[Edge, Edge],
    kill_mode: tuple[str, int],
    max_steps: int = 350,
) -> tuple[bool, list[Point] | None, str]:
    """Simultaneously optimize ALL 2n vertex coordinates via smooth squared-hinge
    gradient descent to satisfy:
      - ALL T0 triangles orient2d > margin
      - ALL T1 triangles orient2d > margin
      - ALL hull CCW turns orient2d > margin
      - ALL keep_quads strictly convex (4 CCW turns > margin) & empty (kept outside)
      - kill_quad violated via `kill_mode`:
          ('turn', k): make turn k of kill_quad's CCW cycle < -margin
          ('inside', w): put vertex w strictly inside all 4 CCW sides of kill_quad > margin
    Then round to exact integers (scaling if needed) and verify 100% with exact `int` geometry!
    """
    ok_k, kccw = is_empty_convex_quad_direct(
        pts, kill_quad[0][0], kill_quad[0][1], kill_quad[1][0], kill_quad[1][1]
    )
    if not ok_k or kccw is None:
        return False, None, "kill_quad already invalid"

    # Build target kill triples FIRST so emptiness-side selection never artificially contradicts them!
    kill_triples: list[tuple[int, int, int]] = []
    mode_tag, param = kill_mode
    q0, q1, q2, q3 = kccw
    cyc = (q0, q1, q2, q3)
    if mode_tag == "turn":
        a = cyc[param % 4]
        b = cyc[(param + 1) % 4]
        c = cyc[(param + 2) % 4]
        # Want orient2d(a, b, c) < 0 <=> orient2d(a, c, b) > 0
        kill_triples.append((a, c, b))
    elif mode_tag == "inside":
        w = param
        for s in range(4):
            kill_triples.append((cyc[s], cyc[(s + 1) % 4], w))
    else:
        raise ValueError(mode_tag)

    kill_rev_set: set[tuple[int, int, int]] = set()
    for a, b, c in kill_triples:
        # Opposite cyclic orientations of kill_triples
        kill_rev_set.update([(a, c, b), (c, b, a), (b, a, c)])

    # Build list of positive-orientation triples (a, b, c) that MUST stay > 0
    pos_triples: list[tuple[int, int, int]] = []
    pos_triples.extend(t0_tris)
    pos_triples.extend(t1_tris)
    m_h = len(hull_ccw)
    for i in range(m_h):
        pos_triples.append((hull_ccw[i], hull_ccw[(i + 1) % m_h], hull_ccw[(i + 2) % m_h]))

    keep_ccw_list: list[tuple[int, int, int, int]] = []
    for (u, v), (u2, v2) in keep_quads:
        ok_q, qccw = is_empty_convex_quad_direct(pts, u, v, u2, v2)
        if not ok_q or qccw is None:
            return False, None, "keep_quad already invalid"
        keep_ccw_list.append(qccw)
        kq0, kq1, kq2, kq3 = qccw
        pos_triples.extend([(kq0, kq1, kq2), (kq1, kq2, kq3), (kq2, kq3, kq0), (kq3, kq0, kq1)])
        # Keep external points outside keep_quad on a negative side that does NOT contradict kill_triples!
        for w in range(len(pts)):
            if w in qccw:
                continue
            neg_sides: list[tuple[int, tuple[int, int, int]]] = []
            for s in range(4):
                qa, qb = qccw[s], qccw[(s + 1) % 4]
                o = orient2d(pts[qa], pts[qb], pts[w])
                if o < 0:
                    neg_sides.append((-o, (qb, qa, w)))
            # Prefer non-contradicting negative side with largest margin
            non_contra = [item for item in neg_sides if item[1] not in kill_rev_set]
            chosen_pool = non_contra if non_contra else neg_sides
            if chosen_pool:
                chosen_pool.sort(reverse=True)
                pos_triples.append(chosen_pool[0][1])

    # Deduplicate positive triples
    pos_triples = sorted(set(pos_triples))

    # Quick algebraic contradiction check: if any kill_triple is the EXACT reversal of a pos_triple!
    pos_set = set()
    for a, b, c in pos_triples:
        pos_set.add((a, b, c))
        pos_set.add((b, c, a))
        pos_set.add((c, a, b))
    for a, b, c in kill_triples:
        if (a, c, b) in pos_set:
            return False, None, f"algebraic contradiction: ({a},{c},{b}) directly locked positive"

    # Normalize coordinates to O(1) for numerical optimization, then rescale back to exact ints!
    X0 = np.array(pts, dtype=np.float64)
    scale0 = float(np.max(np.abs(X0))) or 1.0
    X = X0 / scale0
    n = len(pts)

    margin = 0.008
    kill_margin = 0.015
    lr = 0.08
    # Adam-style adaptive gradient descent on hinge penalty
    m_adam = np.zeros_like(X)
    v_adam = np.zeros_like(X)

    for step in range(1, max_steps + 1):
        grad = np.zeros_like(X)
        loss_pos = 0.0
        loss_kill = 0.0

        for a, b, c in pos_triples:
            o = _orient_f(X, a, b, c)
            if o < margin:
                diff = margin - o
                loss_pos += diff * diff
                ga, gb, gc = _orient_grad(X, a, b, c)
                w_g = -2.0 * diff * 4.0  # strong weight on keeping constraints valid
                grad[a, 0] += w_g * ga[0]
                grad[a, 1] += w_g * ga[1]
                grad[b, 0] += w_g * gb[0]
                grad[b, 1] += w_g * gb[1]
                grad[c, 0] += w_g * gc[0]
                grad[c, 1] += w_g * gc[1]

        for a, b, c in kill_triples:
            o = _orient_f(X, a, b, c)
            if o < kill_margin:
                diff = kill_margin - o
                loss_kill += diff * diff
                ga, gb, gc = _orient_grad(X, a, b, c)
                w_g = -2.0 * diff * 1.5
                grad[a, 0] += w_g * ga[0]
                grad[a, 1] += w_g * ga[1]
                grad[b, 0] += w_g * gb[0]
                grad[b, 1] += w_g * gb[1]
                grad[c, 0] += w_g * gc[0]
                grad[c, 1] += w_g * gc[1]

        # Weak tether to stay bounded
        grad += 1e-4 * (X - X0 / scale0)

        if loss_pos == 0.0 and loss_kill == 0.0:
            break

        m_adam = 0.85 * m_adam + 0.15 * grad
        v_adam = 0.98 * v_adam + 0.02 * (grad * grad)
        m_hat = m_adam / (1.0 - 0.85**step)
        v_hat = v_adam / (1.0 - 0.98**step)
        X -= lr * m_hat / (np.sqrt(v_hat) + 1e-8)

        # Periodically test exact integer rounding once kill_triples flip positive!
        if step % 35 == 0 or (loss_pos < 1e-6 and loss_kill < 1e-6):
            for mult in (10000, 100000):
                cand = [(int(round(X[i, 0] * mult)), int(round(X[i, 1] * mult))) for i in range(n)]
                ok_k2, _ = is_empty_convex_quad_direct(
                    cand, kill_quad[0][0], kill_quad[0][1], kill_quad[1][0], kill_quad[1][1]
                )
                if ok_k2:
                    continue
                ok_gp, _ = check_general_position(cand)
                if not ok_gp:
                    continue
                if any(orient2d(cand[a], cand[b], cand[c]) <= 0 for a, b, c in t0_tris):
                    continue
                if any(orient2d(cand[a], cand[b], cand[c]) <= 0 for a, b, c in t1_tris):
                    continue
                if any(
                    not is_empty_convex_quad_direct(cand, u, v, u2, v2)[0]
                    for (u, v), (u2, v2) in keep_quads
                ):
                    continue
                cctx = GeometryContext(cand)
                if cctx.validate_triangulation(t0)[0] and cctx.validate_triangulation(t1)[0]:
                    return True, cand, f"killed at step={step} mult={mult}"

    # Final check
    for mult in (10000, 100000, 1000000):
        cand = [(int(round(X[i, 0] * mult)), int(round(X[i, 1] * mult))) for i in range(n)]
        ok_k2, _ = is_empty_convex_quad_direct(
            cand, kill_quad[0][0], kill_quad[0][1], kill_quad[1][0], kill_quad[1][1]
        )
        if ok_k2:
            continue
        ok_gp, _ = check_general_position(cand)
        if not ok_gp:
            continue
        if any(orient2d(cand[a], cand[b], cand[c]) <= 0 for a, b, c in t0_tris):
            continue
        if any(orient2d(cand[a], cand[b], cand[c]) <= 0 for a, b, c in t1_tris):
            continue
        if any(
            not is_empty_convex_quad_direct(cand, u, v, u2, v2)[0]
            for (u, v), (u2, v2) in keep_quads
        ):
            continue
        cctx = GeometryContext(cand)
        if cctx.validate_triangulation(t0)[0] and cctx.validate_triangulation(t1)[0]:
            return True, cand, f"killed at final mult={mult}"

    return False, None, f"infeasible/stalled (loss_pos={loss_pos:.5f}, loss_kill={loss_kill:.5f})"


def attack_existing_four(cb_path: Path) -> bool:
    """Run Attack 1: multi-vertex deformation to kill Q_kill on the 4 threewing seeds."""
    cb = json.loads(cb_path.read_text(encoding="utf-8"))
    by_name = {s["name"]: s for s in cb}
    target_names = [
        "threewing_sealed_m5_b1",
        "threewing_sparse3_m5_b1",
        "threewing_sealed_m5_b2",
        "threewing_sealed_m6_b1",
    ]

    print("=== ATTACK 1: Multi-Vertex Simultaneous Deformation on 4 crit_nontriv>=1 Three-Wing Seeds ===")
    for name in target_names:
        s = by_name[name]
        pts = parse_points(s["points"])
        ctx = GeometryContext(pts)
        t0 = parse_edges(s["t0"], ctx.n)
        t1 = parse_edges(s["t_target"], ctx.n)
        ell, _ = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=12)

        is_ce, crit_idxs, avoid_list, core_sz = analyze_crit_and_core(ctx, t0, t1, ell)
        print(f"\n[{name}] n={ctx.n}, ell={ell}, crit_nontriv={len(crit_idxs)}, |Core|={core_sz}")
        if is_ce:
            print("ALREADY CE!")
            return True

        t0_tris = ccw_triangles_of(ctx, t0)
        t1_tris = ccw_triangles_of(ctx, t1)

        for fi, flips_f in avoid_list:
            fl = ctx.flips[fi]
            keep_quads = extract_used_quads(flips_f)
            print(f"  Targeting Q_kill={fl.old_edge}->{fl.new_edge} ccw={fl.ccw_quad} (keep_quads={len(keep_quads)})")

            # Try all 4 non-convex turns + 4 nearest external points pushed inside!
            modes: list[tuple[str, int]] = [("turn", k) for k in range(4)]
            q_verts = set(fl.ccw_quad)
            cx = sum(pts[w][0] for w in fl.ccw_quad) // 4
            cy = sum(pts[w][1] for w in fl.ccw_quad) // 4
            others = sorted(
                (w for w in range(ctx.n) if w not in q_verts),
                key=lambda w: (pts[w][0] - cx) ** 2 + (pts[w][1] - cy) ** 2,
            )
            for w in others[:4]:
                modes.append(("inside", w))

            for mode in modes:
                ok_def, cand_pts, msg = deform_multi_vertex_kill_quad(
                    pts, t0, t1, t0_tris, t1_tris, ctx.hull, keep_quads, (fl.old_edge, fl.new_edge), mode
                )
                if ok_def and cand_pts is not None:
                    cctx = GeometryContext(cand_pts)
                    df, rf = exact_parallel_distance_sat(cctx, t0, t1, False, max_depth=ell)
                    rh = solve_sat_depth(cctx, t0, t1, df, preserve_happy=True)
                    print(
                        f"    >>> MULTI-VERTEX KILL SUCCESS ({mode}): {msg} | "
                        f"old_flips={len(ctx.flips)} new_flips={len(cctx.flips)} | "
                        f"new d_free={df} SAT_happy({df})={rh.sat}!!!"
                    )
                    if not rh.sat:
                        ts = int(time.time())
                        out = Path(f"artifacts/witness_raw_{ts}_3wing.json")
                        out.write_text(
                            json.dumps(
                                {
                                    "name": f"{name}_mvkill_{mode[0]}_{mode[1]}",
                                    "points": [[x, y] for x, y in cand_pts],
                                    "t0": [[u, v] for u, v in sorted(t0)],
                                    "t_target": [[u, v] for u, v in sorted(t1)],
                                    "ell_star": df,
                                    "path": [[[u, v] for u, v in sorted(ti)] for ti in rf.triangulations],
                                },
                                indent=2,
                            )
                            + "\n",
                            encoding="utf-8",
                        )
                        print(f"    !!! COUNTEREXAMPLE FROZEN TO {out} !!!")
                        return True
                    else:
                        # Diagnose WHY SAT_happy survived! Did a NEW quad rescue SAT_happy?
                        new_quads_added = {
                            (f.old_edge, f.new_edge) for f in cctx.flips
                        } - {(f.old_edge, f.new_edge) for f in ctx.flips}
                        assert rh.flips is not None
                        used_in_rescue = extract_used_quads(rh.flips)
                        rescue_new = used_in_rescue & new_quads_added
                        _, c2, _, core2 = analyze_crit_and_core(cctx, t0, t1, df)
                        print(
                            f"      Rescue diagnosis: new_quads_created={len(new_quads_added)}, "
                            f"new_quads_used_by_P_happy={sorted(rescue_new)[:5]}, "
                            f"post-kill crit_nontriv={len(c2)}, |Core|={core2}"
                        )
                else:
                    print(f"    [fail {mode}] {msg}")
    return False


# ---------------------------------------------------------------------------
# Attack 2: Systematic Asymmetric Parametric 3-Wing Sweep (m = 4..7)
# ---------------------------------------------------------------------------


def make_asymmetric_threewing(
    ms: tuple[int, int, int],
    pulls: tuple[float, float, float],
    bays: tuple[int, int, int],
    bay_push: float,
    lock_mode: str,
    seed_val: int,
) -> tuple[str, list[Point], frozenset[Edge], frozenset[Edge]] | None:
    rng = random.Random(seed_val)
    R = 1800
    # Slight angular asymmetry breaks symmetry and creates varied reflex pinch depths
    angles = [
        math.pi / 2 + rng.uniform(-0.12, 0.12),
        math.pi / 2 + 2.0 * math.pi / 3.0 + rng.uniform(-0.12, 0.12),
        math.pi / 2 + 4.0 * math.pi / 3.0 + rng.uniform(-0.12, 0.12),
    ]
    tips = [(R * math.cos(a), R * math.sin(a)) for a in angles]
    raw_pts: list[Point] = [(int(round(x)), int(round(y))) for x, y in tips]
    chains: list[list[int]] = [[0], [1], [2]]

    for k in range(3):
        x0, y0 = tips[k]
        x1, y1 = tips[(k + 1) % 3]
        mk = ms[k]
        pk = pulls[k]
        for s in range(1, mk - 1):
            t = s / (mk - 1)
            lx = x0 * (1.0 - t) + x1 * t
            ly = y0 * (1.0 - t) + y1 * t
            # Asymmetric bow profile
            pull = pk * (4.0 * t * (1.0 - t))
            chains[k].append(len(raw_pts))
            raw_pts.append((int(round(lx * (1.0 - pull))), int(round(ly * (1.0 - pull)))))
        chains[k].append((k + 1) % 3)

    bay_verts: list[int] = []
    for k in range(3):
        nb = bays[k]
        if nb == 0:
            continue
        x0, y0 = tips[k]
        x1, y1 = tips[(k + 1) % 3]
        mx, my = (x0 + x1) * 0.5, (y0 + y1) * 0.5
        for b in range(nb):
            t = (b + 1.0) / (nb + 1.0)
            lx = x0 * (1.0 - t) + x1 * t
            ly = y0 * (1.0 - t) + y1 * t
            push = bay_push * (0.65 + 0.35 * (4.0 * t * (1.0 - t)))
            px = lx + mx * push
            py = ly + my * push
            bay_verts.append(len(raw_pts))
            raw_pts.append((int(round(px)), int(round(py))))

    pts = jitter_to_general_position(raw_pts, seed=seed_val, max_jitter=13)
    ctx = GeometryContext(pts)

    wall_by_side: list[set[Edge]] = []
    for k in range(3):
        ch = chains[k]
        wall_by_side.append({canon_edge(ch[i], ch[i + 1]) for i in range(len(ch) - 1)})
    all_walls = wall_by_side[0] | wall_by_side[1] | wall_by_side[2]

    # Verify walls do not cross each other
    wall_list = list(all_walls)
    for i in range(len(wall_list)):
        for j in range(i + 1, len(wall_list)):
            if segments_properly_cross(pts, wall_list[i], wall_list[j]):
                return None

    bay_set = set(bay_verts)
    if lock_mode == "sealed_all":
        forced = set(ctx.hull_edges) | all_walls
        bay_edges = [
            e
            for e in ctx.all_edges
            if (e[0] in bay_set or e[1] in bay_set)
            and e not in forced
            and all(not segments_properly_cross(pts, e, w) for w in forced)
        ]
        bay_edges.sort(key=lambda e: edge_length_sq(pts, e))
        for e in bay_edges:
            if all(not segments_properly_cross(pts, e, x) for x in forced):
                forced.add(e)
    elif lock_mode == "sealed_two_walls":
        forced = set(ctx.hull_edges) | wall_by_side[0] | wall_by_side[1]
    elif lock_mode == "walls_only":
        forced = set(ctx.hull_edges) | all_walls
    elif lock_mode == "sparse_mid":
        forced = {
            canon_edge(chains[k][len(chains[k]) // 2 - 1], chains[k][len(chains[k]) // 2])
            for k in range(3)
        }
        # Keep only non-hull
        forced -= ctx.hull_edges
        if not forced:
            return None
    else:
        raise ValueError(lock_mode)

    try:
        t0, t1 = build_max_crossing_pair(ctx, forced, rng, restarts=8)
    except Exception:
        return None
    if t0 == t1 or not ((t0 & t1) - ctx.hull_edges):
        return None
    name = f"tw3_m{ms[0]}{ms[1]}{ms[2]}_p{int(pulls[0]*100)}_{int(pulls[1]*100)}_{int(pulls[2]*100)}_b{bays[0]}{bays[1]}{bays[2]}_{lock_mode}_s{seed_val}"
    return name, pts, t0, t1


def sweep_parametric_threewing(out_path: Path) -> bool:
    print("\n=== ATTACK 2: Systematic Asymmetric Parametric 3-Wing Sweep ===")
    t_start = time.time()
    specs = [
        # (ms, pulls, bays, bay_push, lock_mode, seed)
        ((4, 5, 5), (0.38, 0.50, 0.58), (1, 1, 1), 0.35, "sealed_all", 8101),
        ((4, 5, 5), (0.38, 0.50, 0.58), (1, 1, 1), 0.35, "walls_only", 8102),
        ((5, 5, 5), (0.35, 0.52, 0.62), (1, 1, 1), 0.30, "sealed_all", 8103),
        ((5, 5, 5), (0.35, 0.52, 0.62), (1, 1, 1), 0.30, "walls_only", 8104),
        ((5, 5, 5), (0.35, 0.52, 0.62), (1, 1, 1), 0.30, "sparse_mid", 8105),
        ((5, 5, 5), (0.48, 0.48, 0.64), (1, 2, 1), 0.40, "sealed_all", 8106),
        ((5, 5, 5), (0.48, 0.48, 0.64), (1, 2, 1), 0.40, "walls_only", 8107),
        ((5, 5, 6), (0.40, 0.54, 0.60), (1, 1, 1), 0.32, "sealed_all", 8108),
        ((5, 5, 6), (0.40, 0.54, 0.60), (1, 1, 1), 0.32, "walls_only", 8109),
        ((5, 5, 6), (0.40, 0.54, 0.60), (1, 1, 1), 0.32, "sealed_two_walls", 8110),
        ((5, 6, 6), (0.42, 0.52, 0.60), (1, 1, 0), 0.35, "sealed_all", 8111),
        ((5, 6, 6), (0.42, 0.52, 0.60), (1, 1, 0), 0.35, "walls_only", 8112),
        ((5, 6, 6), (0.36, 0.46, 0.58), (1, 1, 1), 0.25, "sealed_all", 8113),
        ((5, 6, 6), (0.36, 0.46, 0.58), (1, 1, 1), 0.25, "sparse_mid", 8114),
        ((6, 6, 6), (0.38, 0.50, 0.60), (1, 0, 1), 0.35, "sealed_all", 8115),
        ((6, 6, 6), (0.38, 0.50, 0.60), (1, 0, 1), 0.35, "walls_only", 8116),
        ((6, 6, 6), (0.44, 0.54, 0.62), (1, 1, 1), 0.28, "sealed_all", 8117),
        ((6, 6, 6), (0.44, 0.54, 0.62), (1, 1, 1), 0.28, "walls_only", 8118),
        ((4, 6, 6), (0.32, 0.52, 0.62), (1, 1, 1), 0.35, "sealed_all", 8119),
        ((4, 6, 6), (0.32, 0.52, 0.62), (1, 1, 1), 0.35, "walls_only", 8120),
        ((5, 5, 7), (0.38, 0.50, 0.58), (1, 1, 0), 0.35, "sealed_all", 8121),
        ((5, 5, 7), (0.38, 0.50, 0.58), (1, 1, 0), 0.35, "walls_only", 8122),
        ((4, 5, 6), (0.30, 0.48, 0.65), (2, 1, 1), 0.38, "sealed_all", 8123),
        ((4, 5, 6), (0.30, 0.48, 0.65), (2, 1, 1), 0.38, "walls_only", 8124),
        ((5, 5, 5), (0.55, 0.55, 0.55), (1, 1, 1), 0.15, "sealed_all", 8125),
        ((5, 5, 5), (0.55, 0.55, 0.55), (1, 1, 1), 0.15, "walls_only", 8126),
        ((5, 5, 5), (0.62, 0.62, 0.62), (1, 1, 1), 0.22, "sealed_all", 8127),
        ((5, 5, 5), (0.62, 0.62, 0.62), (1, 1, 1), 0.22, "walls_only", 8128),
        ((6, 6, 6), (0.56, 0.56, 0.56), (1, 1, 1), 0.18, "sealed_all", 8129),
        ((6, 6, 6), (0.56, 0.56, 0.56), (1, 1, 1), 0.18, "walls_only", 8130),
    ]

    hot_records: list[dict] = []
    tested = 0
    for spec in specs:
        built = make_asymmetric_threewing(*spec)
        if built is None:
            continue
        name, pts, t0, t1 = built
        ctx = GeometryContext(pts)
        tested += 1
        ell, rf = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=13)
        if ell < 5:
            continue
        is_ce, crit_idxs, _, core_sz = analyze_crit_and_core(ctx, t0, t1, ell)
        if is_ce:
            ts = int(time.time())
            out = Path(f"artifacts/witness_raw_{ts}_3wing.json")
            out.write_text(
                json.dumps(
                    {
                        "name": name,
                        "points": [[x, y] for x, y in pts],
                        "t0": [[u, v] for u, v in sorted(t0)],
                        "t_target": [[u, v] for u, v in sorted(t1)],
                        "ell_star": ell,
                        "path": [[[u, v] for u, v in sorted(ti)] for ti in rf.triangulations],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            print(f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} ell={ell} -> FROZEN TO {out}")
            return True

        if crit_idxs or (core_sz is not None and core_sz <= 6):
            print(
                f"  [HOT] {name:46s} n={ctx.n:2d} ell={ell:2d} "
                f"crit_nontriv={len(crit_idxs)} |Core|={core_sz}"
            )
            hot_records.append(make_seed_record(name, pts, t0, t1))
        else:
            print(f"  [ok ] {name:46s} n={ctx.n:2d} ell={ell:2d} crit=0 |Core|={core_sz}")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(hot_records, indent=2) + "\n", encoding="utf-8")
    print(
        f"Sweep finished ({tested} valid variants in {time.time()-t_start:.1f}s): "
        f"saved {len(hot_records)} high-crit/small-Core 3-wing seeds -> {out_path}"
    )
    return False


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--cb-json", type=Path, default=Path("artifacts/seeds_convex_bay.json"))
    parser.add_argument("--out-hot", type=Path, default=Path("artifacts/seeds_3wing_attack.json"))
    args = parser.parse_args()

    hit1 = attack_existing_four(args.cb_json)
    if hit1:
        return 0
    sweep_parametric_threewing(args.out_hot)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
