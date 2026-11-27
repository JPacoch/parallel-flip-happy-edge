#!/usr/bin/env python3
"""Double-Concave-Fan Zipper & ESHC-Lift Counterexample Hunter (#76).

Single-threaded exact arbitrary-precision integer geometry + PySAT (Cadical195).

Theory of the Double-Concave-Fan Zipper (lifting #75's Double-Sided Degree Pumping):
  - Anchor happy edge h = (u_0, l_0), pivot `a` right of h, splitter `b` left of h.
  - Upper chain U = (u_0, u_1, ..., u_k) strictly CONCAVE toward `a`
    (so u_i lies strictly inside Δ(a, u_{i-1}, u_{i+1}) -> (a, u_i) UNFLIPPABLE in T_0!).
  - Lower chain L = (l_0, l_1, ..., l_k) strictly CONCAVE toward `a`
    (so l_j lies strictly inside Δ(a, l_{j-1}, l_{j+1}) -> (a, l_j) UNFLIPPABLE in T_0!).
  - Happy locks H = {h, (a, u_k), (a, l_k)} (+ optionally U, L boundary edges).
  - Locked lower bound (SAT_happy): With h, (a, u_k), (a, l_k) locked, at every round
    a's two active front edges (a, u_i) and (a, l_j) share Δ(a, u_i, l_j), so
    removing all 2k edges {(a, u_0)..(a, u_{k-1}), (a, l_0)..(a, l_{k-1})} forces
    d_p^happy >= 2k!
  - Free speedup (SAT_free): Round 0 flips h -> ab, splitting Δ(a, u_0, l_0) into
    two disjoint triangles, allowing Rounds 1..k to peel U and L at 2 edges/round!

Two exact probes:
  1. SAT-Guided Free Target Oracle across diverse Zipper geometries (k = 3..7,
     varied b placement & left-side clearing gadgets): directly asks PySAT whether
     ANY valid target T_L keeping H and eliminating all 2k inner fan edges of `a`
     is reachable in L < 2k free rounds! Also checks explicit T_1 targets.
  2. Direct Lift of `artifacts/eshc_ce_1795789849.json` (`ext_dc_n25_L11_456`):
     locks {(5,16), (8,23), (19,23)} (and extended {(5,16), (9,23), (20,23)},
     {(5,16), (10,23), (21,23)}) + bends chains strictly concave around 23.

STOPS AND FREEZES IMMEDIATELY to `artifacts/witness_raw_<ts>_zipper.json` on ANY hit!
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

from pysat.solvers import Solver

from verify_independent import (
    Edge,
    GeometryContext,
    Point,
    canon_edge,
    exact_parallel_distance_sat,
    orient2d,
    point_in_triangle_closed,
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
    out = Path(f"artifacts/witness_raw_{int(time.time())}_zipper.json")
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


def build_zipper_oracle_cnf(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    L: int,
    required_tL: set[Edge],
    forbidden_tL: set[Edge],
    forced_flips: list[tuple[int, Edge, Edge]] | None = None,
) -> tuple[list[list[int]], dict[tuple[Edge, int], int], dict[tuple[int, int], int]]:
    """Build exact Clauses 1-5 CNF for a length-L free path from fixed t0 to ANY
    target T_L satisfying required_tL ⊆ T_L and forbidden_tL ∩ T_L = ∅."""
    interior_edges = [e for e in ctx.all_edges if e not in ctx.hull_edges]
    interior_set = set(interior_edges)

    tri_to_flips: dict[tuple[int, int, int], list[int]] = {}
    for fi, fl in enumerate(ctx.flips):
        for tri in fl.old_triangles:
            tri_to_flips.setdefault(tri, []).append(fi)
    flip_conflicts: list[set[int]] = [set() for _ in range(len(ctx.flips))]
    for flist in tri_to_flips.values():
        for i in range(len(flist)):
            fi = flist[i]
            for j in range(i + 1, len(flist)):
                fj = flist[j]
                flip_conflicts[fi].add(fj)
                flip_conflicts[fj].add(fi)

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

    # Fix T_0
    for e in interior_edges:
        clauses.append([ev[(e, 0)]] if e in t0 else [-ev[(e, 0)]])

    # Target constraints on T_L
    for e in required_tL:
        if e in interior_set:
            clauses.append([ev[(e, L)]])
        elif e not in ctx.hull_edges:
            return [[1], [-1]], ev, fv
    for e in forbidden_tL:
        if e in interior_set:
            clauses.append([-ev[(e, L)]])
        elif e in ctx.hull_edges:
            return [[1], [-1]], ev, fv

    # Transition clauses 1-5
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

    if forced_flips:
        for step, oe, ne in forced_flips:
            fi = ctx.flip_lookup.get((oe, ne))
            if fi is None:
                return [[1], [-1]], ev, fv
            clauses.append([fv[(fi, step)]])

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


def build_zipper_geometry(
    k: int,
    variant: str,
    seed: int,
) -> tuple[list[Point], list[int], list[int], int, int, frozenset[Edge], set[Edge], set[Edge]] | None:
    """Construct an exact Double-Concave-Fan Zipper of parameter k:
      U = [u_0..u_k], L = [l_0..l_k], pivot `a` (right), splitter `b` (left),
      plus optional left-side clearing vertices depending on `variant`.

    Returns (pts, U, L, a, b, t0, happy_locks, fan_to_remove) or None if invalid.
    """
    raw: list[Point] = []
    # Upper chain U: x = 0..k*300, curving upward-concave (y'' > 0 -> bowing DOWN toward x-axis!)
    # Lower chain L: x = 0..k*300, curving downward-concave (y'' < 0 -> bowing UP toward x-axis!)
    U: list[int] = []
    L_idx: list[int] = []

    if variant == "steep_parabola":
        curv = 45
        y0 = 260
        slope = 20
        ax = k * 300 + 600
        ay = 0
        bx = -220
        by = 17
    elif variant == "close_b":
        curv = 35
        y0 = 400
        slope = 10
        ax = k * 300 + 700
        ay = -13
        bx = -80
        by = 23
    elif variant == "far_b":
        curv = 30
        y0 = 350
        slope = 15
        ax = k * 300 + 800
        ay = 11
        bx = -900
        by = -19
    elif variant == "left_fan2":
        curv = 32
        y0 = 360
        slope = 12
        ax = k * 300 + 750
        ay = -9
        bx = -160
        by = 15
    elif variant == "left_fan4_cap":
        curv = 32
        y0 = 360
        slope = 12
        ax = k * 300 + 750
        ay = 7
        bx = -140
        by = -11
    elif variant == "left_pocket_cross":
        curv = 28
        y0 = 380
        slope = 10
        ax = k * 300 + 720
        ay = 5
        bx = -100
        by = 19
    elif variant == "asym_shift":
        curv = 35
        y0 = 340
        slope = 25
        ax = k * 300 + 680
        ay = -180
        bx = -180
        by = 140
    elif variant == "tight_mirror":
        # Tight double-chain where u_i, l_j see each other cleanly and b is close to h
        curv = 22
        y0 = 500
        slope = 5
        ax = k * 300 + 500
        ay = -7
        bx = -50
        by = 9
    else:
        return None

    for i in range(k + 1):
        x = i * 300
        yu = y0 + slope * i + curv * i * i
        yl = -(y0 + slope * i + curv * i * i)
        U.append(len(raw))
        raw.append((x, yu))
        L_idx.append(len(raw))
        raw.append((x, yl))

    a = len(raw)
    raw.append((ax, ay))
    b = len(raw)
    raw.append((bx, by))

    # Add left-side clearing vertices depending on variant
    if variant == "left_fan2":
        raw.append((-450, 520))
        raw.append((-450, -520))
    elif variant == "left_fan4_cap":
        raw.append((-420, 620))
        raw.append((-580, 220))
        raw.append((-580, -220))
        raw.append((-420, -620))
    elif variant == "left_pocket_cross":
        # Multiple left splitters along a vertical/curved left chain so b can hand off crossing edges in parallel!
        raw.append((-240, 240))
        raw.append((-240, -240))
        raw.append((-480, 0))
    elif variant == "tight_mirror":
        # Add 2 helper clearing points left of b
        raw.append((-300, 320))
        raw.append((-300, -320))

    pts = jitter_to_general_position(raw, seed=seed, max_jitter=5)

    # Strictly verify concavity of U and L toward `a`:
    # For every interior i = 1..k-1, u_i must lie strictly inside Δ(a, u_{i-1}, u_{i+1})
    # and l_i must lie strictly inside Δ(a, l_{i-1}, l_{i+1})!
    for i in range(1, k):
        if not point_in_triangle_closed(pts, U[i], a, U[i - 1], U[i + 1]):
            return None
        if not point_in_triangle_closed(pts, L_idx[i], a, L_idx[i - 1], L_idx[i + 1]):
            return None

    ctx = GeometryContext(pts)

    # Check that all fan edges from `a` to U and L, plus h=(u_0,l_0), plus U & L chain edges,
    # plus (b, u_0), (b, l_0) are mutually non-crossing!
    h = canon_edge(U[0], L_idx[0])
    u_chain = {canon_edge(U[i], U[i + 1]) for i in range(k)}
    l_chain = {canon_edge(L_idx[i], L_idx[i + 1]) for i in range(k)}
    a_fan_u = {canon_edge(a, U[i]) for i in range(k + 1)}
    a_fan_l = {canon_edge(a, L_idx[i]) for i in range(k + 1)}
    b_tri = {canon_edge(b, U[0]), canon_edge(b, L_idx[0])}

    forced_t0 = {h} | u_chain | l_chain | a_fan_u | a_fan_l | b_tri
    # Verify non-crossing
    flist = list(forced_t0)
    for i in range(len(flist)):
        for j in range(i + 1, len(flist)):
            if segments_properly_cross(pts, flist[i], flist[j]):
                return None

    by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
    try:
        t0 = complete_triangulation_with_forced(ctx, forced_t0, edge_order=by_len)
    except Exception:
        return None

    # Verify (u_0, l_0) -> (a, b) is a legal flip in T_0!
    if (h, canon_edge(a, b)) not in ctx.flip_lookup:
        return None

    happy_locks = {h, canon_edge(a, U[k]), canon_edge(a, L_idx[k])} | u_chain | l_chain
    fan_to_remove = {canon_edge(a, U[i]) for i in range(k)} | {canon_edge(a, L_idx[i]) for i in range(k)}
    return pts, U, L_idx, a, b, t0, happy_locks, fan_to_remove


def test_explicit_t1s(
    name: str,
    ctx: GeometryContext,
    pts: list[Point],
    U: list[int],
    L_idx: list[int],
    a: int,
    t0: frozenset[Edge],
    happy_locks: set[Edge],
    k: int,
) -> tuple[int, Path | None, list[tuple[str, int, int]]]:
    """Test explicit T_1 triangulations inside the double-chain corridor (zig-zag, u0-fan, l0-fan, uk-fan)."""
    by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
    # Keep outside-corridor edges of t0 unchanged!
    corridor_fan = {canon_edge(a, U[i]) for i in range(k)} | {canon_edge(a, L_idx[i]) for i in range(k)}
    outer_fixed = (t0 - corridor_fan) | happy_locks

    uk_lk = canon_edge(U[k], L_idx[k])
    patterns: list[tuple[str, set[Edge]]] = []

    # Pattern 1: Zig-zag across double chain
    zz: set[Edge] = {uk_lk}
    for i in range(k):
        zz.add(canon_edge(U[i], L_idx[i + 1]))
        if i + 1 < k:
            zz.add(canon_edge(U[i + 1], L_idx[i + 1]))
    patterns.append(("zigzag", zz))

    # Pattern 2: Opposite fan from u_0 (u_0 to l_1..l_k, l_k to u_1..u_{k-1})
    u0f: set[Edge] = {uk_lk} | {canon_edge(U[0], L_idx[j]) for j in range(1, k + 1)} | {canon_edge(L_idx[k], U[i]) for i in range(1, k)}
    patterns.append(("u0fan", u0f))

    # Pattern 3: Opposite fan from u_k & l_k (symmetric meet-in-middle)
    mid = k // 2
    symf: set[Edge] = {uk_lk}
    for i in range(1, mid + 1):
        symf.add(canon_edge(U[0], L_idx[i]))
    for j in range(1, mid + 1):
        symf.add(canon_edge(L_idx[mid], U[j]))
    for i in range(mid + 1, k + 1):
        symf.add(canon_edge(U[mid], L_idx[i]))
    for j in range(mid + 1, k):
        symf.add(canon_edge(L_idx[k], U[j]))
    patterns.append(("midfan", symf))

    # Pattern 4: u_k-fan to l_0..l_{k-1} + l_0-fan to u_1..u_{k-1}
    ukf: set[Edge] = {uk_lk} | {canon_edge(U[k], L_idx[j]) for j in range(k)} | {canon_edge(L_idx[0], U[i]) for i in range(1, k)}
    patterns.append(("ukfan", ukf))

    tested = 0
    results: list[tuple[str, int, int]] = []
    for pname, inner in patterns:
        forced_t1 = set(outer_fixed) | inner
        # Check non-crossing
        fl = list(forced_t1)
        ok = True
        for i in range(len(fl)):
            for j in range(i + 1, len(fl)):
                if segments_properly_cross(pts, fl[i], fl[j]):
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        try:
            t1 = complete_triangulation_with_forced(ctx, forced_t1, edge_order=by_len)
        except Exception:
            continue
        tested += 1
        # Check SAT_happy(2k-1) first (we expect UNSAT because of the 2k lower bound!)
        # Actually check SAT_free(2k-1) FIRST — super fast!
        rf_lt = solve_sat_depth(ctx, t0, t1, 2 * k - 1, preserve_happy=False, verify_model=False)
        if rf_lt.sat:
            # WHOA! d_free <= 2k-1! Find exact d_free and test SAT_happy(d_free)!
            d_free, rf = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=2 * k - 1)
            rh = solve_sat_depth(ctx, t0, t1, d_free, preserve_happy=True, verify_model=True)
            if not rh.sat:
                assert rf.triangulations is not None
                ce_p = freeze_ce(f"{name}_{pname}", pts, t0, t1, d_free, rf.triangulations)
                return tested, ce_p, results
            results.append((pname, d_free, d_free))
        else:
            # Confirm d_free == 2k or >= 2k
            rf_2k = solve_sat_depth(ctx, t0, t1, 2 * k, preserve_happy=False, verify_model=False)
            rh_2k = solve_sat_depth(ctx, t0, t1, 2 * k, preserve_happy=True, verify_model=False) if rf_2k.sat else None
            if rf_2k.sat and rh_2k is not None and not rh_2k.sat:
                # d_free == 2k < d_happy!!
                rf_full = solve_sat_depth(ctx, t0, t1, 2 * k, preserve_happy=False, verify_model=True)
                assert rf_full.triangulations is not None
                ce_p = freeze_ce(f"{name}_{pname}", pts, t0, t1, 2 * k, rf_full.triangulations)
                return tested, ce_p, results
            results.append((pname, 2 * k if rf_2k.sat else 99, 2 * k if (rh_2k and rh_2k.sat) else 99))
    return tested, None, results


def run_zipper_oracle() -> tuple[int, int, Path | None]:
    print("=== ATTACK 1: Double-Concave-Fan Zipper SAT-Guided Oracle & Explicit Targets ===")
    variants = [
        "steep_parabola",
        "close_b",
        "far_b",
        "left_fan2",
        "left_fan4_cap",
        "left_pocket_cross",
        "asym_shift",
        "tight_mirror",
    ]
    oracle_queries = 0
    explicit_checked = 0

    for k in (3, 4, 5, 6):
        print(f"\n--- k = {k} (happy lower bound >= 2k = {2*k}, hunting free L <= {2*k-1}!) ---")
        for vi, var in enumerate(variants):
            # Keep n <= 20 for fast PySAT
            if k == 6 and var in ("left_fan4_cap", "left_pocket_cross"):
                continue
            built = build_zipper_geometry(k, var, seed=41000 + k * 100 + vi)
            if built is None:
                print(f"  [skip] k={k} {var}: invalid geometry")
                continue
            pts, U, L_idx, a, b, t0, happy_locks, fan_to_remove = built
            ctx = GeometryContext(pts)
            h = canon_edge(U[0], L_idx[0])

            # 1A: SAT-guided free oracle at L = 2k - 1!
            # Test BOTH lock sets:
            #   full_locks = {h, (a,u_k), (a,l_k)} | U_chain | L_chain
            #   min_locks  = {h, (a,u_k), (a,l_k)}
            L_test = 2 * k - 1
            for lock_tag, req_locks in [
                ("full", happy_locks),
                ("min3", {h, canon_edge(a, U[k]), canon_edge(a, L_idx[k])}),
            ]:
                # Force round 0: h -> ab so solver focuses directly on the broken-h branch!
                clauses, ev, fv = build_zipper_oracle_cnf(
                    ctx, t0, L_test, req_locks, fan_to_remove, forced_flips=[(0, h, canon_edge(a, b))]
                )
                oracle_queries += 1
                t_q = time.time()
                with Solver(name="cadical195", bootstrap_with=clauses) as s:
                    sat = s.solve()
                    dt = time.time() - t_q
                    if sat:
                        mset = {lit for lit in s.get_model() if lit > 0}
                        tris_f, flips_f = decode_path(ctx, mset, ev, fv, L_test)
                        tL = tris_f[-1]
                        d_free, rf = exact_parallel_distance_sat(ctx, t0, tL, False, max_depth=L_test)
                        rh = solve_sat_depth(ctx, t0, tL, d_free, preserve_happy=True, verify_model=True)
                        if not rh.sat:
                            assert rf.triangulations is not None
                            ce_p = freeze_ce(f"zipper_k{k}_{var}_{lock_tag}", pts, t0, tL, d_free, rf.triangulations)
                            print(f"  [!!! COUNTEREXAMPLE !!!] k={k} {var} ({lock_tag}) d_free={d_free} < d_happy -> {ce_p}")
                            return oracle_queries, explicit_checked, ce_p
                        # Whoa! Free reached T_L in <= 2k-1 AND happy ALSO reached T_L in d_free!
                        # Inspect WHY happy dodged the 2k lower bound!
                        happy_int = sorted((t0 & tL) - ctx.hull_edges)
                        print(
                            f"  [SAT-BOTH!] k={k} {var:17s} ({lock_tag:4s}) n={ctx.n:2d} L={L_test} -> "
                            f"d_free={d_free} == d_happy ({dt:.2f}s) | broken_locks_in_happy? check U/L!"
                        )
                        if lock_tag == "full":
                            print(f"    P_free[0..3]: {flips_f[:4]}")
                            assert rh.flips is not None
                            print(f"    P_happy[0..3]: {rh.flips[:4]}")
                    else:
                        if lock_tag == "full":
                            print(f"  [UNSAT-FREE] k={k} {var:17s} ({lock_tag:4s}) n={ctx.n:2d} L={L_test} ({dt:.2f}s) -> b CANNOT clear in < 2k!")
                        else:
                            print(f"  [UNSAT-FREE] k={k} {var:17s} ({lock_tag:4s}) n={ctx.n:2d} L={L_test} ({dt:.2f}s)")

            # 1B: Explicit T_1 patterns (fast for k <= 5)
            if k <= 5:
                n_exp, ce_p, res = test_explicit_t1s(f"zip_k{k}_{var}", ctx, pts, U, L_idx, a, t0, happy_locks, k)
                explicit_checked += n_exp
                if ce_p is not None:
                    print(f"  [!!! COUNTEREXAMPLE (EXPLICIT) !!!] k={k} {var} -> {ce_p}")
                    return oracle_queries, explicit_checked, ce_p
                if res:
                    rstr = ", ".join(f"{pn}:{df}/{dh}" for pn, df, dh in res)
                    print(f"    explicit(df/dh): {rstr}")

    return oracle_queries, explicit_checked, None


def run_eshc_ce_lift() -> tuple[int, Path | None]:
    """Attack 2: Directly lift `artifacts/eshc_ce_1795789849.json` (`ext_dc_n25_L11_456`).
    Vertices: 0..10 upper chain, 11..21 lower chain, 22 far-left, 23 pivot (right), 24 splitter (mid-left).
    Take the exact sub-polygon around h=(5,16) + 23 + 24 + chains 5..8, 16..19 (k=3) and 5..9, 16..20 (k=4)
    and full 25-pt point set (bent extra concave around 23), lock {(5,16), (u_k, 23), (l_k, 23)},
    and test both SAT-guided free oracle AND explicit flipped targets!"""
    print("\n=== ATTACK 2: Direct Lift of `artifacts/eshc_ce_1795789849.json` ===")
    data = json.loads(Path("artifacts/eshc_ce_1795789849.json").read_text(encoding="utf-8"))
    orig_pts: list[Point] = [(int(x), int(y)) for x, y in data["points"]]
    checked = 0

    # First check concavity of original 5..10 and 16..21 toward 23
    u_ok = [point_in_triangle_closed(orig_pts, i, 23, i - 1, i + 1) for i in range(6, 10)]
    l_ok = [point_in_triangle_closed(orig_pts, i, 23, i - 1, i + 1) for i in range(17, 21)]
    print(f"  Original ext_dc_n25 concavity toward 23: U(6..9)={u_ok}, L(17..20)={l_ok}")

    # Test induced sub-point-sets (exact coordinates from eshc_ce_1795789849.json!)
    # Subsets: k=3 ({5..8, 16..19, 23, 24, 4, 15, 22}), k=4 ({5..9, 16..20, 23, 24, 4, 15, 22}),
    # k=5 ({5..10, 16..21, 23, 24, 4, 15, 22}) + full n=25!
    for tag, keep_idx, k_val in [
        ("eshc_sub_k3", [5, 6, 7, 8, 16, 17, 18, 19, 23, 24, 4, 15, 22], 3),
        ("eshc_sub_k4", [5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 23, 24, 4, 15, 22], 4),
        ("eshc_sub_k5", [5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 23, 24, 4, 15, 22], 5),
        ("eshc_sub_k4_leftall", [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], 4),
    ]:
        old_to_new = {old: new for new, old in enumerate(keep_idx)}
        pts = [orig_pts[old] for old in keep_idx]
        U = [old_to_new[5 + i] for i in range(k_val + 1)]
        L_idx = [old_to_new[16 + i] for i in range(k_val + 1)]
        a = old_to_new[23]
        b = old_to_new[24]
        ctx = GeometryContext(pts)
        h = canon_edge(U[0], L_idx[0])
        u_chain = {canon_edge(U[i], U[i + 1]) for i in range(k_val)}
        l_chain = {canon_edge(L_idx[i], L_idx[i + 1]) for i in range(k_val)}
        a_fan = {canon_edge(a, U[i]) for i in range(k_val + 1)} | {canon_edge(a, L_idx[i]) for i in range(k_val + 1)}
        b_tri = {canon_edge(b, U[0]), canon_edge(b, L_idx[0])}
        forced_t0 = {h} | u_chain | l_chain | a_fan | b_tri
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        t0 = complete_triangulation_with_forced(ctx, forced_t0, edge_order=by_len)
        happy_locks = {h, canon_edge(a, U[k_val]), canon_edge(a, L_idx[k_val])} | u_chain | l_chain
        fan_to_remove = {canon_edge(a, U[i]) for i in range(k_val)} | {canon_edge(a, L_idx[i]) for i in range(k_val)}

        # Check SAT-guided oracle for L = 2*k_val - 1!
        L_test = 2 * k_val - 1
        clauses, ev, fv = build_zipper_oracle_cnf(
            ctx, t0, L_test, happy_locks, fan_to_remove, forced_flips=[(0, h, canon_edge(a, b))]
        )
        checked += 1
        t_q = time.time()
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
            dt = time.time() - t_q
            if sat:
                mset = {lit for lit in s.get_model() if lit > 0}
                tris_f, _ = decode_path(ctx, mset, ev, fv, L_test)
                tL = tris_f[-1]
                d_free, rf = exact_parallel_distance_sat(ctx, t0, tL, False, max_depth=L_test)
                rh = solve_sat_depth(ctx, t0, tL, d_free, preserve_happy=True, verify_model=True)
                if not rh.sat:
                    assert rf.triangulations is not None
                    ce_p = freeze_ce(tag, pts, t0, tL, d_free, rf.triangulations)
                    print(f"  [!!! COUNTEREXAMPLE (ESHC LIFT) !!!] {tag} d_free={d_free} -> {ce_p}")
                    return checked, ce_p
                print(f"  [SAT-BOTH] {tag} n={ctx.n} L={L_test} -> d_free={d_free}==d_happy ({dt:.2f}s)")
            else:
                print(f"  [UNSAT-FREE] {tag:20s} n={ctx.n:2d} k={k_val} L={L_test} ({dt:.2f}s) -> free CANNOT beat 2k={2*k_val}!")

        # Also test explicit targets on eshc_sub_k3, k4, k5
        if ctx.n <= 18:
            n_exp, ce_p, res = test_explicit_t1s(tag, ctx, pts, U, L_idx, a, t0, happy_locks, k_val)
            checked += n_exp
            if ce_p is not None:
                print(f"  [!!! COUNTEREXAMPLE (ESHC LIFT EXPLICIT) !!!] {tag} -> {ce_p}")
                return checked, ce_p
            if res:
                print(f"    explicit(df/dh): {', '.join(f'{pn}:{df}/{dh}' for pn, df, dh in res)}")

    return checked, None


def main() -> int:
    t0 = time.time()
    q1, e1, ce1 = run_zipper_oracle()
    if ce1 is not None:
        return 0
    c2, ce2 = run_eshc_ce_lift()
    if ce2 is not None:
        return 0
    print(
        f"\nZipper & ESHC-lift probe done in {time.time()-t0:.1f}s: "
        f"oracle_queries={q1}, explicit_zipper={e1}, eshc_lift_checks={c2}, CEs=0."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
