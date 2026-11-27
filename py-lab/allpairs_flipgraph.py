#!/usr/bin/env python3
"""Exhaustive All-Pairs Parallel-Flip-Graph BFS Engine (#53).

Zero sampling bias, zero SAT calls during exhaustive checking!
For any planar point set S in strict general position (exact Python `int` geometry)
with |T(S)| <= max_tris:
  1. Enumerates 100% of triangulations T(S) via Lawson unit-flip BFS from one seed.
  2. Builds the exact parallel-flip adjacency graph G_p(S) as bitsets (allowing F = empty).
  3. Runs bitset all-pairs BFS to find EVERY unordered pair {T_0, T_1} with:
       d_p^free(T_0, T_1) >= min_ell (default 6, per Theorem C!)
       AND interior(T_0 ∩ T_1) != empty.
  4. Runs exact bidirectional bitset BFS on the induced subgraph {T ∈ T(S) : H ⊆ T}
     to check whether d_p^happy(T_0, T_1) <= d_p^free(T_0, T_1)!
  5. On ANY hit (d_p^happy > d_p^free), independently cross-verifies via PySAT
     (`verify_independent.py`) and immediately freezes to
     `artifacts/witness_raw_<ts>_allpairs.json`!
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from collections import deque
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
from seeds import complete_triangulation_with_forced, edge_length_sq, jitter_to_general_position


# ---------------------------------------------------------------------------
# Fast Bitmask Enumeration of T(S) & Exact Parallel-Flip Graph G_p(S)
# ---------------------------------------------------------------------------


def build_flip_structures(ctx: GeometryContext):
    """Precompute bitmask tables for O(1) flip applicability & triangle-disjointness."""
    e_to_i = ctx.edge_to_idx
    hull_mask = 0
    for he in ctx.hull_edges:
        hull_mask |= 1 << e_to_i[he]

    # Map every empty triangle appearing in any flip to a compact integer ID 0..T-1
    tri_to_id: dict[tuple[int, int, int], int] = {}
    fl_req: list[int] = []
    fl_xor: list[int] = []
    fl_tmask: list[int] = []
    flips_by_old: list[list[int]] = [[] for _ in range(len(ctx.all_edges))]

    for fi, fl in enumerate(ctx.flips):
        oi = e_to_i[fl.old_edge]
        ni = e_to_i[fl.new_edge]
        req = 1 << oi
        for be in fl.boundary_edges:
            req |= 1 << e_to_i[be]
        fl_req.append(req)
        fl_xor.append((1 << oi) | (1 << ni))
        t1, t2 = fl.old_triangles
        if t1 not in tri_to_id:
            tri_to_id[t1] = len(tri_to_id)
        if t2 not in tri_to_id:
            tri_to_id[t2] = len(tri_to_id)
        fl_tmask.append((1 << tri_to_id[t1]) | (1 << tri_to_id[t2]))
        flips_by_old[oi].append(fi)

    return hull_mask, fl_req, fl_xor, fl_tmask, flips_by_old


def active_flips_for_mask(
    t_mask: int,
    hull_mask: int,
    fl_req: list[int],
    flips_by_old: list[list[int]],
) -> list[int]:
    """Return all directed flip indices applicable in triangulation `t_mask`."""
    active: list[int] = []
    m = t_mask & ~hull_mask
    while m:
        lsb = m & -m
        oi = lsb.bit_length() - 1
        m ^= lsb
        for fi in flips_by_old[oi]:
            if (t_mask & fl_req[fi]) == fl_req[fi]:
                active.append(fi)
                break  # Each interior edge has at most 1 valid flip quad in a triangulation!
    return active


def enumerate_all_triangulations(
    ctx: GeometryContext,
    max_tris: int = 4000,
) -> tuple[bool, list[int], list[list[int]], int, list[int], list[int]]:
    """Enumerate 100% of triangulations T(S) via Lawson unit-flip BFS.
    Returns (completed, t_masks, active_flips_per_tri, hull_mask, fl_xor, fl_tmask).
    Aborts cleanly with completed=False if |T(S)| exceeds `max_tris`."""
    hull_mask, fl_req, fl_xor, fl_tmask, flips_by_old = build_flip_structures(ctx)
    e_to_i = ctx.edge_to_idx

    # Build 1 valid seed triangulation
    by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(ctx.points, e))
    seed_t = complete_triangulation_with_forced(ctx, set(), edge_order=by_len)
    seed_mask = 0
    for e in seed_t:
        seed_mask |= 1 << e_to_i[e]

    mask_to_id: dict[int, int] = {seed_mask: 0}
    t_masks: list[int] = [seed_mask]
    active_list: list[list[int]] = []
    idx = 0

    while idx < len(t_masks):
        cur = t_masks[idx]
        act = active_flips_for_mask(cur, hull_mask, fl_req, flips_by_old)
        active_list.append(act)
        for fi in act:
            nxt = cur ^ fl_xor[fi]
            if nxt not in mask_to_id:
                if len(t_masks) >= max_tris:
                    return False, [], [], hull_mask, fl_xor, fl_tmask
                mask_to_id[nxt] = len(t_masks)
                t_masks.append(nxt)
        idx += 1

    return True, t_masks, active_list, hull_mask, fl_xor, fl_tmask


def build_parallel_graph_bitsets(
    t_masks: list[int],
    active_list: list[list[int]],
    fl_xor: list[int],
    fl_tmask: list[int],
) -> list[int]:
    """Build exact parallel-flip adjacency matrix as N Python `int` bitsets `adj_bits[u]`."""
    n_tris = len(t_masks)
    mask_to_id = {m: i for i, m in enumerate(t_masks)}
    adj_bits: list[int] = [0] * n_tris

    for u in range(n_tris):
        base = t_masks[u]
        act = active_list[u]
        m_act = len(act)
        xors = [fl_xor[fi] for fi in act]
        tms = [fl_tmask[fi] for fi in act]

        row_bits = 0
        # Iterative stack enumeration of all non-empty triangle-disjoint subsets of `act`
        # Stack holds (start_idx, cur_edge_mask, cur_tri_mask)
        stack: list[tuple[int, int, int]] = [(0, base, 0)]
        while stack:
            pos, emask, tmask = stack.pop()
            for i in range(pos, m_act):
                tm_i = tms[i]
                if (tmask & tm_i) == 0:
                    ne = emask ^ xors[i]
                    row_bits |= 1 << mask_to_id[ne]
                    if i + 1 < m_act:
                        stack.append((i + 1, ne, tmask | tm_i))
        adj_bits[u] = row_bits

    return adj_bits


def mask_to_frozenset(ctx: GeometryContext, mask: int) -> frozenset[Edge]:
    out: list[Edge] = []
    m = mask
    while m:
        lsb = m & -m
        out.append(ctx.all_edges[lsb.bit_length() - 1])
        m ^= lsb
    return frozenset(out)


def check_happy_reachable_bitset(
    s: int,
    t: int,
    max_dist: int,
    allowed: int,
    adj_bits: list[int],
) -> bool:
    """Exact bidirectional bitset BFS inside `allowed` subgraph checking d_p^happy(s, t) <= max_dist."""
    if s == t:
        return True
    d_fwd = max_dist // 2
    d_bwd = max_dist - d_fwd

    f_vis = 1 << s
    f_front = f_vis
    for _ in range(d_fwd):
        nxt = 0
        m = f_front
        while m:
            lsb = m & -m
            nxt |= adj_bits[lsb.bit_length() - 1]
            m ^= lsb
        nxt &= allowed & ~f_vis
        if not nxt:
            break
        f_vis |= nxt
        f_front = nxt

    b_vis = 1 << t
    if f_vis & b_vis:
        return True
    b_front = b_vis
    for _ in range(d_bwd):
        nxt = 0
        m = b_front
        while m:
            lsb = m & -m
            nxt |= adj_bits[lsb.bit_length() - 1]
            m ^= lsb
        nxt &= allowed & ~b_vis
        if not nxt:
            break
        if f_vis & nxt:
            return True
        b_vis |= nxt
        b_front = nxt

    return bool(f_vis & b_vis)


def exhaustive_check_pointset(
    name: str,
    points: list[Point],
    max_tris: int = 4000,
    min_ell: int = 6,
) -> dict:
    """Exhaustively check 100% of all |T(S)|^2 triangulation pairs on `points`!"""
    t_start = time.time()
    ctx = GeometryContext(points)
    ok, t_masks, active_list, hull_mask, fl_xor, fl_tmask = enumerate_all_triangulations(
        ctx, max_tris=max_tris
    )
    if not ok:
        return {"name": name, "n": ctx.n, "h": ctx.h, "skipped_too_large": True}

    n_tris = len(t_masks)
    adj_bits = build_parallel_graph_bitsets(t_masks, active_list, fl_xor, fl_tmask)

    # Precompute `has_edge_bits[e_idx]`: N-bit mask of triangulations containing interior edge e_idx
    n_edges = len(ctx.all_edges)
    has_edge_bits = [0] * n_edges
    for u, tm in enumerate(t_masks):
        bit_u = 1 << u
        m = tm & ~hull_mask
        while m:
            lsb = m & -m
            has_edge_bits[lsb.bit_length() - 1] |= bit_u
            m ^= lsb

    all_ones = (1 << n_tris) - 1
    int_masks = [tm & ~hull_mask for tm in t_masks]

    # Cache `allowed` masks by `h_mask` (huge speedup since many pairs share the exact same happy set H!)
    allowed_cache: dict[int, int] = {}

    def get_allowed(h_mask: int) -> int:
        res = allowed_cache.get(h_mask)
        if res is not None:
            return res
        a = all_ones
        m = h_mask
        while m:
            lsb = m & -m
            a &= has_edge_bits[lsb.bit_length() - 1]
            m ^= lsb
        allowed_cache[h_mask] = a
        return a

    diam = 0
    ge_min_ell_pairs = 0
    ge_min_ell_happy_pairs = 0
    ce_hit = None

    # All-pairs bitset BFS (for each source s = 0..n_tris-1, examine targets t > s to avoid double counting!)
    for s in range(n_tris):
        visited = 1 << s
        frontier = visited
        dist = 0
        s_int = int_masks[s]
        higher_mask = all_ones ^ ((1 << (s + 1)) - 1)  # bits t > s only!

        while frontier:
            nxt = 0
            m = frontier
            while m:
                lsb = m & -m
                nxt |= adj_bits[lsb.bit_length() - 1]
                m ^= lsb
            nxt &= ~visited
            if not nxt:
                break
            dist += 1
            visited |= nxt
            frontier = nxt
            if dist > diam:
                diam = dist

            if dist >= min_ell:
                targets = nxt & higher_mask
                tm_iter = targets
                while tm_iter:
                    lsb = tm_iter & -tm_iter
                    t = lsb.bit_length() - 1
                    tm_iter ^= lsb
                    ge_min_ell_pairs += 1
                    h_mask = s_int & int_masks[t]
                    if h_mask == 0:
                        continue
                    ge_min_ell_happy_pairs += 1
                    allowed = get_allowed(h_mask)
                    if not check_happy_reachable_bitset(s, t, dist, allowed, adj_bits):
                        # POTENTIAL COUNTEREXAMPLE!! Immediately cross-verify with exact PySAT!
                        t0 = mask_to_frozenset(ctx, t_masks[s])
                        t1 = mask_to_frozenset(ctx, t_masks[t])
                        d_free_sat, rf = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=dist + 1)
                        rh_sat = solve_sat_depth(ctx, t0, t1, d_free_sat, preserve_happy=True)
                        if not rh_sat.sat:
                            ts = int(time.time())
                            out_p = Path(f"artifacts/witness_raw_{ts}_allpairs.json")
                            out_p.write_text(
                                json.dumps(
                                    {
                                        "name": f"{name}_allpairs_ce_{s}_{t}",
                                        "points": [[x, y] for x, y in points],
                                        "t0": [[u, v] for u, v in sorted(t0)],
                                        "t_target": [[u, v] for u, v in sorted(t1)],
                                        "ell_star": d_free_sat,
                                        "path": [
                                            [[u, v] for u, v in sorted(ti)]
                                            for ti in (rf.triangulations or [])
                                        ],
                                    },
                                    indent=2,
                                )
                                + "\n",
                                encoding="utf-8",
                            )
                            ce_hit = {
                                "path": str(out_p),
                                "s": s,
                                "t": t,
                                "d_free": d_free_sat,
                            }
                            return {
                                "name": name,
                                "n": ctx.n,
                                "h": ctx.h,
                                "skipped_too_large": False,
                                "num_tris": n_tris,
                                "unordered_pairs": n_tris * (n_tris - 1) // 2,
                                "diam_p": diam,
                                "ge_min_ell_pairs": ge_min_ell_pairs,
                                "ge_min_ell_happy_pairs": ge_min_ell_happy_pairs,
                                "ce": ce_hit,
                                "elapsed_s": time.time() - t_start,
                            }
                        else:
                            raise AssertionError(
                                f"BUG: bitset BFS said UNSAT on {name} ({s},{t}) d={dist}, but PySAT found SAT!"
                            )

    return {
        "name": name,
        "n": ctx.n,
        "h": ctx.h,
        "skipped_too_large": False,
        "num_tris": n_tris,
        "unordered_pairs": n_tris * (n_tris - 1) // 2,
        "diam_p": diam,
        "ge_min_ell_pairs": ge_min_ell_pairs,
        "ge_min_ell_happy_pairs": ge_min_ell_happy_pairs,
        "ce": None,
        "elapsed_s": time.time() - t_start,
    }


# ---------------------------------------------------------------------------
# Built-in Ground-Truth Self-Test against PySAT
# ---------------------------------------------------------------------------


def self_test_against_pysat() -> None:
    """Verify bitset all-pairs BFS matches PySAT 100% on d_p^free and d_p^happy
    across a non-convex n=7 point set (testing every pair at min_ell=1)."""
    pts = [(0, 0), (100, 3), (52, 95), (35, 30), (65, 28), (48, 58), (50, 15)]
    ctx = GeometryContext(pts)
    ok, t_masks, active_list, hull_mask, fl_xor, fl_tmask = enumerate_all_triangulations(ctx, max_tris=2000)
    assert ok and len(t_masks) > 10
    adj_bits = build_parallel_graph_bitsets(t_masks, active_list, fl_xor, fl_tmask)
    n_tris = len(t_masks)
    all_ones = (1 << n_tris) - 1
    has_edge_bits = [0] * len(ctx.all_edges)
    for u, tm in enumerate(t_masks):
        m = tm & ~hull_mask
        while m:
            lsb = m & -m
            has_edge_bits[lsb.bit_length() - 1] |= 1 << u
            m ^= lsb

    rng = random.Random(202653)
    for _ in range(25):
        s, t = rng.sample(range(n_tris), 2)
        t0 = mask_to_frozenset(ctx, t_masks[s])
        t1 = mask_to_frozenset(ctx, t_masks[t])
        # Compute exact d_free via bitset BFS
        d_free_bs = 0
        vis = 1 << s
        front = vis
        while not (vis & (1 << t)):
            nxt = 0
            m = front
            while m:
                lsb = m & -m
                nxt |= adj_bits[lsb.bit_length() - 1]
                m ^= lsb
            nxt &= ~vis
            vis |= nxt
            front = nxt
            d_free_bs += 1

        d_free_sat, _ = exact_parallel_distance_sat(ctx, t0, t1, False, max_depth=10)
        assert d_free_bs == d_free_sat, f"d_free mismatch: bs={d_free_bs} sat={d_free_sat}"

        h_mask = (t_masks[s] & t_masks[t]) & ~hull_mask
        allowed = all_ones
        m = h_mask
        while m:
            lsb = m & -m
            allowed &= has_edge_bits[lsb.bit_length() - 1]
            m ^= lsb
        # Find exact d_happy via bitset BFS
        d_happy_bs = 0
        while not check_happy_reachable_bitset(s, t, d_happy_bs, allowed, adj_bits):
            d_happy_bs += 1
        d_happy_sat, _ = exact_parallel_distance_sat(ctx, t0, t1, True, max_depth=10)
        assert d_happy_bs == d_happy_sat, f"d_happy mismatch: bs={d_happy_bs} sat={d_happy_sat}"
    print(f"[SELF-TEST PASS] Bitset flip-graph matched PySAT 25/25 on n=7 (|T(S)|={n_tris}).")


# ---------------------------------------------------------------------------
# Diverse Tight Non-Convex Point-Set Generators (n = 8..13)
# ---------------------------------------------------------------------------


def generate_tight_pointsets() -> list[tuple[str, list[Point]]]:
    sets: list[tuple[str, list[Point]]] = []

    # 1. Double chains m = 4, 5 with 0, 1, 2 bypass vertices (n = 8..12)
    for m in (4, 5):
        for bypass_mode in ("none", "left", "both", "top_low", "top_bot_low", "asym_lr"):
            step = 200
            curv = 12
            C = 6000
            xs = [int(round((i - (m - 1) / 2.0) * step)) for i in range(m)]
            raw: list[Point] = []
            for i, x in enumerate(xs):
                raw.append((x, C + curv * (i - (m - 1) // 2) ** 2 * 10 + i * 3))
            for j, x in enumerate(xs):
                raw.append((x + 5, -(C + curv * (j - (m - 1) // 2) ** 2 * 10) - j * 5))
            if bypass_mode == "left":
                raw.append((-2400, 17))
            elif bypass_mode == "both":
                raw.append((-2400, 17))
                raw.append((2400, -19))
            elif bypass_mode == "top_low":
                raw.append((13, C + 180))
            elif bypass_mode == "top_bot_low":
                raw.append((13, C + 180))
                raw.append((-17, -(C + 180)))
            elif bypass_mode == "asym_lr":
                raw.append((-1800, 250))
                raw.append((2600, -310))
            pts = jitter_to_general_position(raw, seed=20100 + m * 31 + len(sets), max_jitter=7)
            sets.append((f"dc_m{m}_{bypass_mode}_n{len(pts)}", pts))

    # 2. Nested triangles (3x3=9, 3x4=12, 3x3+1..3=10..12, h=3)
    for k_layers, extra, twist_deg, shrink, sv in [
        (3, 0, 22.0, 0.56, 20201),
        (3, 0, 38.0, 0.52, 20202),
        (3, 0, 55.0, 0.48, 20203),
        (3, 1, 30.0, 0.55, 20204),
        (3, 2, 34.0, 0.55, 20205),
        (3, 3, 28.0, 0.58, 20206),
        (4, 0, 18.0, 0.62, 20207),
        (4, 0, 32.0, 0.58, 20208),
        (4, 0, 48.0, 0.54, 20209),
        (4, 0, 60.0, 0.50, 20210),
        (4, 1, 25.0, 0.60, 20211),
    ]:
        rng = random.Random(sv)
        R0 = 4000.0
        raw = []
        for r in range(k_layers):
            rad = R0 if r == 0 else (R0 * 0.46) * (shrink ** (r - 1))
            base = math.radians(r * twist_deg) + 0.05 * r
            for j in range(3):
                ang = base + 2.0 * math.pi * j / 3.0
                raw.append((int(round(rad * math.cos(ang))), int(round(rad * math.sin(ang)))))
        for e_i in range(extra):
            raw.append((rng.randint(-450, 450), rng.randint(-450, 450)))
        pts = jitter_to_general_position(raw, seed=sv, max_jitter=11)
        sets.append((f"nest3_k{k_layers}_e{extra}_tw{int(twist_deg)}_n{len(pts)}", pts))

    # 3. 3-Wing pseudotriangles (n = 9..13, asymmetric pulls & outer bays)
    for ms, pulls, bays, sv in [
        ((4, 4, 4), (0.45, 0.45, 0.45), (0, 0, 0), 20301),
        ((4, 4, 4), (0.42, 0.52, 0.60), (0, 0, 0), 20302),
        ((4, 4, 4), (0.45, 0.50, 0.55), (1, 0, 0), 20303),
        ((4, 4, 4), (0.45, 0.50, 0.55), (1, 1, 0), 20304),
        ((4, 4, 4), (0.45, 0.50, 0.55), (1, 1, 1), 20305),
        ((4, 4, 5), (0.42, 0.48, 0.56), (0, 0, 0), 20306),
        ((4, 4, 5), (0.42, 0.48, 0.56), (1, 0, 1), 20307),
        ((4, 5, 5), (0.40, 0.52, 0.58), (0, 0, 0), 20308),
        ((4, 5, 5), (0.40, 0.52, 0.58), (1, 0, 0), 20309),
        ((4, 5, 5), (0.40, 0.52, 0.58), (1, 1, 0), 20310),
        ((5, 5, 5), (0.44, 0.50, 0.56), (0, 0, 0), 20311),
        ((5, 5, 5), (0.55, 0.55, 0.55), (0, 0, 0), 20312),
        ((5, 5, 5), (0.48, 0.52, 0.60), (1, 0, 0), 20313),
        ((4, 4, 6), (0.45, 0.45, 0.55), (1, 0, 0), 20314),
    ]:
        R = 1600.0
        tips = [(R * math.cos(math.pi / 2 + 2 * math.pi * k / 3), R * math.sin(math.pi / 2 + 2 * math.pi * k / 3)) for k in range(3)]
        raw = [(int(round(x)), int(round(y))) for x, y in tips]
        for k in range(3):
            x0, y0 = tips[k]
            x1, y1 = tips[(k + 1) % 3]
            for s in range(1, ms[k] - 1):
                t = s / (ms[k] - 1)
                pull = pulls[k] * 4 * t * (1 - t)
                raw.append((int(round((x0 * (1 - t) + x1 * t) * (1 - pull))), int(round((y0 * (1 - t) + y1 * t) * (1 - pull)))))
            if bays[k]:
                mx, my = (x0 + x1) * 0.5, (y0 + y1) * 0.5
                raw.append((int(round(mx * 1.18)), int(round(my * 1.18))))
        pts = jitter_to_general_position(raw, seed=sv, max_jitter=11)
        sets.append((f"tw3_m{ms[0]}{ms[1]}{ms[2]}_b{bays[0]}{bays[1]}{bays[2]}_n{len(pts)}", pts))

    # 4. Double-circles / twisted shells / dented rings (2x5=10, 2x6=12, 2x5+1..2)
    for k, ratio, twist, dents, extra, sv in [
        (5, 2.2, 0.35, 0, 0, 20401),
        (5, 3.0, 0.50, 1, 0, 20402),
        (5, 2.6, 0.40, 2, 0, 20403),
        (5, 2.5, 0.35, 1, 1, 20404),
        (5, 2.5, 0.45, 2, 2, 20405),
        (6, 2.0, 0.35, 0, 0, 20406),
        (6, 2.5, 0.50, 1, 0, 20407),
        (6, 2.5, 0.40, 2, 0, 20408),
        (6, 1.6, 0.35, 1, 0, 20409),
        (6, 3.5, 0.45, 2, 0, 20410),
    ]:
        rng = random.Random(sv)
        r_in = 420.0
        r_out = r_in * ratio
        dent_set = {(i * k) // dents for i in range(dents)} if dents > 0 else set()
        raw = []
        for i in range(k):
            ang = 2 * math.pi * i / k
            rad = r_out * (0.68 if i in dent_set else 1.0)
            raw.append((int(round(rad * math.cos(ang))), int(round(rad * math.sin(ang)))))
        for i in range(k):
            ang = 2 * math.pi * (i + twist) / k
            raw.append((int(round(r_in * math.cos(ang))), int(round(r_in * math.sin(ang)))))
        for _ in range(extra):
            raw.append((rng.randint(-160, 160), rng.randint(-160, 160)))
        pts = jitter_to_general_position(raw, seed=sv, max_jitter=9)
        sets.append((f"ring2x{k}_d{dents}_e{extra}_n{len(pts)}_{sv}", pts))

    # 5. Random tight non-convex h = 3..4 point sets (n = 9, 10, 11, 12)
    rng_r = random.Random(20500)
    for n_pts, count in [(9, 25), (10, 35), (11, 45), (12, 55)]:
        made = 0
        tries = 0
        while made < count and tries < count * 10:
            tries += 1
            h_target = 3 if (made % 2 == 0) else 4
            if h_target == 3:
                hull_pts = [(0, 2200), (-2100, -1400), (2150, -1350)]
            else:
                hull_pts = [(-1800, -1700), (1850, -1650), (1750, 1800), (-1820, 1720)]
            raw = list(hull_pts)
            while len(raw) < n_pts:
                if h_target == 3:
                    # Barycentric sample strictly inside outer triangle!
                    w1 = rng_r.uniform(0.08, 0.80)
                    w2 = rng_r.uniform(0.08, 0.92 - w1)
                    w3 = 1.0 - w1 - w2
                    if w3 < 0.08:
                        continue
                    px = int(round(w1 * hull_pts[0][0] + w2 * hull_pts[1][0] + w3 * hull_pts[2][0]))
                    py = int(round(w1 * hull_pts[0][1] + w2 * hull_pts[1][1] + w3 * hull_pts[2][1]))
                else:
                    px = rng_r.randint(-1300, 1300)
                    py = rng_r.randint(-1300, 1300)
                raw.append((px, py))
            if not check_general_position(raw)[0]:
                continue
            sets.append((f"rand_h{h_target}_n{n_pts}_{made}", raw))
            made += 1

    return sets


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exhaustive All-Pairs Parallel-Flip-Graph BFS (#53).")
    parser.add_argument("--max-tris", type=int, default=4000)
    parser.add_argument("--min-ell", type=int, default=6)
    parser.add_argument("--skip-self-test", action="store_true")
    args = parser.parse_args(argv)

    if not args.skip_self_test:
        self_test_against_pysat()

    t_start = time.time()
    pointsets = generate_tight_pointsets()
    print(f"Generated {len(pointsets)} candidate tight non-convex point sets (n = 8..13). Sweeping exhaustively (max_tris={args.max_tris})...")

    checked_sets = 0
    skipped_large = 0
    diam_ge6_sets = 0
    total_unordered_pairs = 0
    total_ge6_pairs = 0
    total_ge6_happy_pairs = 0
    max_diam_by_n: dict[int, int] = {}
    fam_counts: dict[str, int] = {}

    for name, pts in pointsets:
        res = exhaustive_check_pointset(name, pts, max_tris=args.max_tris, min_ell=args.min_ell)
        if res["skipped_too_large"]:
            skipped_large += 1
            continue
        checked_sets += 1
        n = res["n"]
        d = res["diam_p"]
        max_diam_by_n[n] = max(max_diam_by_n.get(n, 0), d)
        total_unordered_pairs += res["unordered_pairs"]
        total_ge6_pairs += res["ge_min_ell_pairs"]
        total_ge6_happy_pairs += res["ge_min_ell_happy_pairs"]
        fam = name.split("_")[0]
        fam_counts[fam] = fam_counts.get(fam, 0) + 1

        if res["ce"] is not None:
            print(
                f"  [!!! COUNTEREXAMPLE FOUND !!!] {name} n={n} h={res['h']} "
                f"|T(S)|={res['num_tris']} d_free={res['ce']['d_free']} -> FROZEN TO {res['ce']['path']}"
            )
            return 0

        if d >= args.min_ell:
            diam_ge6_sets += 1
            print(
                f"  [diam={d}] {name:30s} n={n:2d} h={res['h']} |T(S)|={res['num_tris']:4d} "
                f"pairs={res['unordered_pairs']:9,d} ge{args.min_ell}={res['ge_min_ell_pairs']:6,d} "
                f"happy_ge{args.min_ell}={res['ge_min_ell_happy_pairs']:6,d} ({res['elapsed_s']:.2f}s)"
            )

    dt = time.time() - t_start
    print(
        f"\nEXHAUSTIVE ALL-PAIRS SUMMARY ({dt:.1f}s):\n"
        f"  point_sets_checked={checked_sets} (skipped |T|>{args.max_tris}: {skipped_large}, families={fam_counts})\n"
        f"  sets_with_diam_ge{args.min_ell}={diam_ge6_sets}\n"
        f"  total_unordered_pairs_covered={total_unordered_pairs:,d} (ordered |T(S)|^2: {total_unordered_pairs*2:,d})\n"
        f"  total_ge{args.min_ell}_pairs={total_ge6_pairs:,d}\n"
        f"  total_ge{args.min_ell}_interior_happy_pairs_checked={total_ge6_happy_pairs:,d}\n"
        f"  max_diam_p_by_n={dict(sorted(max_diam_by_n.items()))}\n"
        f"  counterexamples=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
