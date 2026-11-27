#!/usr/bin/env python3
"""Zipper Scaling Table (k = 5..9) & Small-n (n = 13..15, k = 4, 5) Counterexample Probe (#79).

1. Verifies the explicit closed-form Half-Zipper infinite family for k = 5, 6, 7, 8, 9
   (n = 2k + 4 = 14, 16, 18, 20, 22):
     - T_0: fan from `a` to U[0..k], L[0..k] + h = (u_0, l_0) + b framing (u_0, l_0)
     - T_1: identical outside the corridor, alternating zig-zag inside (U[0..k], L[0..k])
       with ONLY ONE broken happy edge h = (u_0, l_0)!
     - Computes EXACT d_p^free and EXACT d_p^happy (and explicit verified free path)
       in single-threaded PySAT (Cadical195) to produce the clean scaling table:
         (k, n, h, ell_free, d_happy, gap, broken_happy).
2. Probes n = 13..15 (asymmetric k_U, k_L in {(4,4),(4,5),(5,5),(5,6),(4,6)} and k=4,5
   with extra splitters / unconstrained F_0) to see if any n <= 15 or ell* <= 10 CE exists.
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
    point_in_triangle_closed,
    segments_properly_cross,
    solve_sat_depth,
)
from seeds import (
    complete_triangulation_with_forced,
    edge_length_sq,
    jitter_to_general_position,
)
from test_zipper_ce import build_zipper_oracle_cnf, decode_path


def build_clean_zipper_pair(
    k_u: int,
    k_l: int,
    seed: int,
    extra_left: int = 0,
    b_pos: tuple[int, int] = (-80, 23),
) -> tuple[list[Point], list[int], list[int], int, int, frozenset[Edge], frozenset[Edge], set[Edge], set[Edge]] | None:
    """Build exact clean Zipper (S, T_0, T_1) where T_0 and T_1 are IDENTICAL outside the
    corridor (U, L, a), and T_1 has a clean alternating zig-zag inside (U, L)."""
    raw: list[Point] = []
    U: list[int] = []
    L_idx: list[int] = []
    curv = 12
    y0 = 1000
    slope = 0
    k_max = max(k_u, k_l)
    for i in range(k_u + 1):
        x = i * 300
        yu = y0 + slope * i + curv * i * i
        U.append(len(raw))
        raw.append((x, yu))
    for j in range(k_l + 1):
        x = j * 300
        yl = -(y0 + slope * j + curv * j * j)
        L_idx.append(len(raw))
        raw.append((x, yl))
    a = len(raw)
    raw.append((k_max * 300 + 700, -13))
    b = len(raw)
    raw.append(b_pos)
    if extra_left >= 1:
        raw.append((-260, 260))
    if extra_left >= 2:
        raw.append((-260, -260))

    pts = jitter_to_general_position(raw, seed=seed, max_jitter=5)
    for i in range(1, k_u):
        if not point_in_triangle_closed(pts, U[i], a, U[i - 1], U[i + 1]):
            return None
    for j in range(1, k_l):
        if not point_in_triangle_closed(pts, L_idx[j], a, L_idx[j - 1], L_idx[j + 1]):
            return None

    ctx = GeometryContext(pts)
    h = canon_edge(U[0], L_idx[0])
    u_chain = {canon_edge(U[i], U[i + 1]) for i in range(k_u)}
    l_chain = {canon_edge(L_idx[j], L_idx[j + 1]) for j in range(k_l)}
    a_fan_u = {canon_edge(a, U[i]) for i in range(k_u + 1)}
    a_fan_l = {canon_edge(a, L_idx[j]) for j in range(k_l + 1)}
    b_tri = {canon_edge(b, U[0]), canon_edge(b, L_idx[0])}

    forced_t0 = {h} | u_chain | l_chain | a_fan_u | a_fan_l | b_tri
    by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
    try:
        t0 = complete_triangulation_with_forced(ctx, forced_t0, edge_order=by_len)
    except Exception:
        return None

    # Build clean zig-zag inside (U, L) keeping EVERY exterior edge of t0 identical!
    fan_remove = {canon_edge(a, U[i]) for i in range(k_u)} | {canon_edge(a, L_idx[j]) for j in range(k_l)}
    happy_locks = {h, canon_edge(a, U[k_u]), canon_edge(a, L_idx[k_l])} | u_chain | l_chain

    # Alternating zig-zag from (U[0], L[0]) to (U[k_u], L[k_l])
    zz: set[Edge] = {canon_edge(U[k_u], L_idx[k_l])}
    iu, il = 0, 0
    while iu < k_u or il < k_l:
        if iu < k_u and (il == k_l or iu <= il):
            iu += 1
        else:
            il += 1
        zz.add(canon_edge(U[iu], L_idx[il]))

    t1_edges = (t0 - fan_remove) | zz
    try:
        t1 = complete_triangulation_with_forced(ctx, t1_edges, edge_order=by_len)
    except Exception:
        return None
    if len(t1) != ctx.expected_edge_count:
        return None

    return pts, U, L_idx, a, b, t0, t1, happy_locks, fan_remove


def build_explicit_half_zipper_path(
    ctx: GeometryContext,
    U: list[int],
    L_idx: list[int],
    a: int,
    b: int,
    t0: frozenset[Edge],
    m: int,
) -> tuple[list[frozenset[Edge]], frozenset[Edge]] | None:
    """Explicitly construct the closed-form Half-Zipper parallel flip path of length
    2 + m + 2*max(m, k-m) for symmetric k = len(U) - 1, breaking ONLY h = (u_0, l_0)!"""
    k = len(U) - 1
    assert len(L_idx) - 1 == k
    cur = set(t0)
    tris = [frozenset(cur)]

    def apply_round(pairs: list[tuple[Edge, Edge]]) -> bool:
        nonlocal cur
        nxt = set(cur)
        for oe, ne in pairs:
            if oe not in nxt:
                return False
            nxt.remove(oe)
            nxt.add(ne)
        f_nxt = frozenset(nxt)
        ok, msg, _ = ctx.verify_parallel_flip(tris[-1], f_nxt)
        if not ok:
            return False
        cur = nxt
        tris.append(f_nxt)
        return True

    # Round 0: u_0 l_0 -> a b
    if not apply_round([(canon_edge(U[0], L_idx[0]), canon_edge(a, b))]):
        return None
    # Rounds 1..m: peel U[i-1]-a -> U[i]-b AND L[i-1]-a -> L[i]-b simultaneously!
    for i in range(1, m + 1):
        if not apply_round([
            (canon_edge(a, U[i - 1]), canon_edge(b, U[i])),
            (canon_edge(a, L_idx[i - 1]), canon_edge(b, L_idx[i])),
        ]):
            return None
    # Round m+1: a b -> U[m] L[m]
    if not apply_round([(canon_edge(a, b), canon_edge(U[m], L_idx[m]))]):
        return None

    # Simultaneous left-half (clearing b -> u_0 l_0 in 2m rounds) and
    # right-half (clearing a -> u_k l_k in 2(k-m) rounds)!
    # Left half peel sequence from (U[m], L[m]) down to (U[0], L[0]):
    left_seq: list[tuple[Edge, Edge]] = []
    lu, ll = m, m
    while lu > 0 or ll > 0:
        if ll >= lu:
            # flip (b, L[ll]) -> (U[lu], L[ll-1])
            left_seq.append((canon_edge(b, L_idx[ll]), canon_edge(U[lu], L_idx[ll - 1])))
            ll -= 1
        else:
            # flip (b, U[lu]) -> (U[lu-1], L[ll])
            left_seq.append((canon_edge(b, U[lu]), canon_edge(U[lu - 1], L_idx[ll])))
            lu -= 1
    # Right half peel sequence from (U[m], L[m]) up to (U[k], L[k]):
    right_seq: list[tuple[Edge, Edge]] = []
    ru, rl = m, m
    while ru < k or rl < k:
        if ru <= rl:
            # flip (a, U[ru]) -> (U[ru+1], L[rl])
            right_seq.append((canon_edge(a, U[ru]), canon_edge(U[ru + 1], L_idx[rl])))
            ru += 1
        else:
            # flip (a, L[rl]) -> (U[ru], L[rl+1])
            right_seq.append((canon_edge(a, L_idx[rl]), canon_edge(U[ru], L_idx[rl + 1])))
            rl += 1

    steps_par = max(len(left_seq), len(right_seq))
    for s in range(steps_par):
        rnd: list[tuple[Edge, Edge]] = []
        if s < len(left_seq):
            rnd.append(left_seq[s])
        if s < len(right_seq):
            rnd.append(right_seq[s])
        if not apply_round(rnd):
            return None

    return tris, tris[-1]


def main() -> int:
    t_start = time.time()

    print("=== PART 1: Small-n (n = 13..15) Zipper Oracle Probe (k = 4, 5 & asymmetric) ===")
    small_hits = 0
    for k_u, k_l, extra, bpos in [
        (4, 4, 0, (-80, 23)),
        (4, 4, 1, (-80, 23)),
        (4, 5, 0, (-80, 23)),
        (4, 5, 1, (-80, 23)),
        (5, 5, 0, (-80, 23)),
        (5, 5, 0, (-30, 11)),
        (5, 5, 0, (-500, 17)),
        (5, 5, 1, (-80, 23)),
        (4, 6, 0, (-80, 23)),
        (5, 6, 0, (-80, 23)),
    ]:
        built = build_clean_zipper_pair(k_u, k_l, seed=51000 + k_u * 100 + k_l * 10 + extra, extra_left=extra, b_pos=bpos)
        if built is None:
            continue
        pts, U, L_idx, a, b, t0, t1, happy_locks, fan_rem = built
        ctx = GeometryContext(pts)
        # Happy LB is k_u + k_l; probe unconstrained free oracle at L = k_u + k_l - 1!
        L_try = k_u + k_l - 1
        clauses, ev, fv = build_zipper_oracle_cnf(ctx, t0, L_try, happy_locks, fan_rem, forced_flips=None)
        tq = time.time()
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
            dt = time.time() - tq
            status = "SAT!!" if sat else "UNSAT"
            print(f"  ({k_u},{k_l}) extra={extra} b={bpos} n={ctx.n:2d} L={L_try:2d} (< {k_u+k_l}): {status} ({dt:.2f}s)")
            if sat:
                mset = {lit for lit in s.get_model() if lit > 0}
                tris_f, _ = decode_path(ctx, mset, ev, fv, L_try)
                tL = tris_f[-1]
                d_free, rf = exact_parallel_distance_sat(ctx, t0, tL, False, max_depth=L_try)
                rh = solve_sat_depth(ctx, t0, tL, d_free, preserve_happy=True, verify_model=True)
                if not rh.sat:
                    small_hits += 1
                    out = Path(f"artifacts/witness_raw_{int(time.time())}_zipper_n{ctx.n}.json")
                    assert rf.triangulations is not None
                    out.write_text(
                        json.dumps({
                            "name": f"zipper_{k_u}_{k_l}_n{ctx.n}",
                            "points": [[x, y] for x, y in pts],
                            "t0": [[u, v] for u, v in sorted(t0)],
                            "t_target": [[u, v] for u, v in sorted(tL)],
                            "ell_star": d_free,
                            "path": [[[u, v] for u, v in sorted(ti)] for ti in rf.triangulations],
                        }, indent=2) + "\n",
                        encoding="utf-8",
                    )
                    print(f"    [!!! SMALLER CE FOUND !!!] n={ctx.n} d_free={d_free} < d_happy -> {out}")

    print("\n=== PART 2: Exact Closed-Form Half-Zipper Scaling Table (k = 5, 6, 7, 8, 9, 10) ===")
    rows: list[dict] = []
    for k in (5, 6, 7, 8, 9, 10):
        built = build_clean_zipper_pair(k, k, seed=52000 + k)
        assert built is not None
        pts, U, L_idx, a, b, t0, _, happy_locks, fan_rem = built
        ctx = GeometryContext(pts)
        m = k // 2
        res_hz = build_explicit_half_zipper_path(ctx, U, L_idx, a, b, t0, m)
        assert res_hz is not None, f"Half-zipper path failed for k={k}"
        tris_hz, t_target = res_hz
        hz_len = len(tris_hz) - 1
        happy_int = (t0 & t_target) - ctx.hull_edges
        broken_int = sorted(e for e in happy_int if any(e not in ti for ti in tris_hz))

        # Verify exact d_free (check SAT_free(hz_len - 1)!) and exact d_happy (check SAT_happy(2k - 1) and SAT_happy(2k))!
        t1 = time.time()
        rf_prev = solve_sat_depth(ctx, t0, t_target, hz_len - 1, preserve_happy=False, verify_model=False)
        d_free_exact = hz_len if not rf_prev.sat else exact_parallel_distance_sat(ctx, t0, t_target, False, max_depth=hz_len - 1)[0]

        rh_prev = solve_sat_depth(ctx, t0, t_target, 2 * k - 1, preserve_happy=True, verify_model=False)
        if not rh_prev.sat:
            rh_2k = solve_sat_depth(ctx, t0, t_target, 2 * k, preserve_happy=True, verify_model=False)
            d_happy_exact = 2 * k if rh_2k.sat else -1
        else:
            d_happy_exact, _ = exact_parallel_distance_sat(ctx, t0, t_target, True, max_depth=2 * k - 1)
        dt = time.time() - t1

        gap = d_happy_exact - d_free_exact
        print(
            f"  k={k} n={ctx.n:2d} h={ctx.h} m={m} | d_free={d_free_exact:2d} (formula {2+m+2*max(m,k-m):2d}), "
            f"d_happy={d_happy_exact:2d} (2k={2*k:2d}), gap=+{gap} | int_happy={len(happy_int)}, "
            f"broken={broken_int} ({dt:.2f}s)"
        )
        rows.append({
            "k": k,
            "n": ctx.n,
            "h": ctx.h,
            "m": m,
            "d_free": d_free_exact,
            "d_happy": d_happy_exact,
            "gap": gap,
            "interior_happy": len(happy_int),
            "broken_happy": [[u, v] for u, v in broken_int],
        })

        # Save the ultra-clean single-broken-edge k=6 (n=16, ell*=11, d_happy=12) and k=8 (n=20, ell*=14, d_happy=16)!
        if k in (6, 8):
            out = Path(f"artifacts/witness_zipper_clean_k{k}_n{ctx.n}.json")
            out.write_text(
                json.dumps({
                    "name": f"half_zipper_clean_k{k}_n{ctx.n}",
                    "points": [[x, y] for x, y in pts],
                    "t0": [[u, v] for u, v in sorted(t0)],
                    "t_target": [[u, v] for u, v in sorted(t_target)],
                    "ell_star": d_free_exact,
                    "d_happy": d_happy_exact,
                    "path": [[[u, v] for u, v in sorted(ti)] for ti in tris_hz],
                }, indent=2) + "\n",
                encoding="utf-8",
            )

    Path("artifacts/zipper_scaling_table.json").write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nScaling & small-n probe done in {time.time()-t_start:.1f}s (small_n<=15 hits: {small_hits}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
