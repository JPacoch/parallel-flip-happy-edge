#!/usr/bin/env python3
"""Single-threaded exact-integer probe for #36:
1. Asymmetric Double-Chain C(U, L) U {p} and C(U, L) U {p, q} (m = 5, 6, 7, 8):
   Fix T_0 = T_bot (and also random T_0) and sweep 100+ diverse T_target monotone lattice
   triangulations inside C(U, L) (zig-zags, balanced chords, mid-channel fans, stair-steps,
   random monotone paths with (u_1, l_0) in T_target, NOT just opposing T_top!).
2. S-Shaped Inflection Chains (half concave, half convex, m = 5..8) + bypass apices.
3. Double-Chains with 1–2 Interior Steiner Reflex Pins inside the channel (m = 5..7).

Filters strictly for ell* >= 5, tests SAT_happy(ell*) immediately (freezing any CE to
artifacts/witness_raw_<ts>_asymdc.json), and scores exact `crit_nontriv` AND verifier's
#31 5-point Grassmann-Plucker `crit_unentailed` check!
"""

from __future__ import annotations

import argparse
import itertools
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
from quad_blocker import ccw_triangles_of, extract_used_quads


# ---------------------------------------------------------------------------
# Exact Verifier #31 5-Point Grassmann-Plucker Entailment & crit_unentailed
# ---------------------------------------------------------------------------


def is_gp5_entailed(n: int, pos_set: set[tuple[int, int, int]], a: int, b: int, c: int) -> bool:
    """True iff 5-point Grassmann-Plucker identity over `pos_set` forces orient(a, b, c) > 0:
    orient(p, q, r)*orient(p, d, e) = orient(p, q, d)*orient(p, r, e) - orient(p, q, e)*orient(p, r, d).
    """

    def sgn(x: int, y: int, z: int) -> int:
        if (x, y, z) in pos_set:
            return 1
        if (x, z, y) in pos_set:
            return -1
        return 0

    for p, q, r in ((a, b, c), (b, c, a), (c, a, b)):
        for d in range(n):
            if d == p or d == q or d == r:
                continue
            spqd = sgn(p, q, d)
            sprd = sgn(p, r, d)
            if spqd == 0 and sprd == 0:
                continue
            for e in range(n):
                if e == p or e == q or e == r or e == d:
                    continue
                spde = sgn(p, d, e)
                if spde == 0:
                    continue
                t1 = spqd * sgn(p, r, e)
                if t1 == 0:
                    continue
                t2 = sgn(p, q, e) * sprd
                if t2 == -t1 and t1 * spde == 1:
                    return True
    return False


def eval_crit_unentailed(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t1: frozenset[Edge],
    ell: int,
) -> tuple[bool, int, int, int | None]:
    """Returns (is_ce, crit_nontriv_count, crit_unentailed_count, min_core_size_est)."""
    ch, _, fvh, _ = build_cnf(ctx, t0, t1, ell, preserve_happy=True)
    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=ch) as sh:
        if not sh.solve():
            return True, 0, 0, 0
        mh = {l for l in sh.get_model() if l > 0}
        used_h = sorted({fi for st in range(ell) for fi in range(len(ctx.flips)) if fvh[(fi, st)] in mh})
        bb_h = [fi for fi in used_h if not sh.solve(assumptions=[-fvh[(fi, st)] for st in range(ell)])]

    if not bb_h:
        return False, 0, 0, None

    cf, _, fvf, _ = build_cnf(ctx, t0, t1, ell, preserve_happy=False)
    t0_tris = ccw_triangles_of(ctx, t0)
    t1_tris = ccw_triangles_of(ctx, t1)
    base_pos: set[tuple[int, int, int]] = set()
    for a, b, c in t0_tris + t1_tris:
        base_pos.update([(a, b, c), (b, c, a), (c, a, b)])

    crit_nt = 0
    crit_unent = 0
    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=cf) as sf:
        for fi in bb_h:
            fl = ctx.flips[fi]
            if fl.old_edge in t0 and fl.new_edge in t1:
                continue
            rev_fi = ctx.flip_lookup.get((fl.new_edge, fl.old_edge))
            assump = [-fvf[(fi, st)] for st in range(ell)]
            if rev_fi is not None:
                assump += [-fvf[(rev_fi, st)] for st in range(ell)]
            if not sf.solve(assumptions=assump):
                continue
            crit_nt += 1
            mf = {l for l in sf.get_model() if l > 0}
            flips_f = [
                [
                    (ctx.flips[j].old_edge, ctx.flips[j].new_edge)
                    for j in range(len(ctx.flips))
                    if fvf[(j, st)] in mf
                ]
                for st in range(ell)
            ]
            kq = extract_used_quads(flips_f)
            pos_set = set(base_pos)
            for (u, v), (u2, v2) in kq:
                _, qc = is_empty_convex_quad_direct(ctx.points, u, v, u2, v2)
                assert qc is not None
                for tr in (
                    (qc[0], qc[1], qc[2]),
                    (qc[1], qc[2], qc[3]),
                    (qc[2], qc[3], qc[0]),
                    (qc[3], qc[0], qc[1]),
                ):
                    pos_set.update([tr, (tr[1], tr[2], tr[0]), (tr[2], tr[0], tr[1])])
            q0, q1, q2, q3 = fl.ccw_quad
            turns = ((q0, q1, q2), (q1, q2, q3), (q2, q3, q0), (q3, q0, q1))
            if any(
                (a, b, c) not in pos_set and not is_gp5_entailed(ctx.n, pos_set, a, b, c)
                for a, b, c in turns
            ):
                crit_unent += 1

    core_est = 1 if crit_nt > 0 else None
    return False, crit_nt, crit_unent, core_est


# ---------------------------------------------------------------------------
# Family A: Asymmetric Double-Chain C(U, L) U {p} / {p, q} (m = 5, 6, 7, 8)
# ---------------------------------------------------------------------------


def lattice_path_to_channel_edges(U: Sequence[int], L: Sequence[int], path: str) -> set[Edge]:
    """Convert monotone lattice path of (m-1) 'R' and (m-1) 'U' steps from (0,0) to (m-1,m-1)
    into the (2m-3) interior channel diagonals of C(U, L).
    Each vertex (i, j) along the path corresponds to diagonal (U[i], L[j])."""
    i, j = 0, 0
    edges: set[Edge] = set()
    for ch in path[:-1]:  # endpoints (0,0) and (m-1,m-1) are boundary edges
        if ch == "R":
            i += 1
        else:
            j += 1
        edges.add(canon_edge(U[i], L[j]))
    return edges


def sample_diverse_lattice_paths(m: int, count: int, rng: random.Random) -> list[tuple[str, str]]:
    """Generate diverse monotone paths of length 2*(m-1) with (m-1) 'R' and (m-1) 'U',
    explicitly including paths where (u_1, l_0) in T_target (i.e. starting with 'R'!),
    Wait: in T_bot, we connect U[0] to L[1..m-1] -> path = 'U'*(m-1) + 'R'*(m-1)!
    So eliminating U[0]'s fan means starting with 'R' -> diagonal (U[1], L[0]) in T_target!"""
    k = m - 1
    named: list[tuple[str, str]] = []
    seen: set[str] = set()

    def add(tag: str, p: str) -> None:
        assert p.count("R") == k and p.count("U") == k
        if p not in seen:
            seen.add(p)
            named.append((tag, p))

    # 1. Zig-zag starting with R: R U R U ...
    add("zigzag_RU", "RU" * k)
    # 2. Double-step stair: R R U U ...
    r_left, u_left, chunks = k, k, []
    while r_left or u_left:
        take_r = min(2, r_left)
        chunks.append("R" * take_r)
        r_left -= take_r
        take_u = min(2, u_left)
        chunks.append("U" * take_u)
        u_left -= take_u
    add("stair2_RU", "".join(chunks))
    # 3. Mid-channel fans: R^{a} U^{k} R^{k-a} for a = 1..k-1 (puts a fan at U[a] instead of U[m-1]!)
    for a in range(1, k):
        add(f"midfan_a{a}", "R" * a + "U" * k + "R" * (k - a))
    # 4. Balanced half-step + zigzag variants
    for a in range(1, k):
        rem_r = k - a
        p_bal = "R" * a + "U" * (k // 2) + "R" * rem_r + "U" * (k - k // 2)
        add(f"step_a{a}", p_bal)
    # 5. Opposite T_top (R^k U^k) as baseline
    add("T_top", "R" * k + "U" * k)

    # 6. Exhaustive (for m=5, only 35 paths starting with R!) or rich random sampling
    if m == 5:
        for comb in itertools.combinations(range(1, 2 * k), k - 1):
            chars = ["U"] * (2 * k)
            chars[0] = "R"  # guarantees (U[1], L[0]) in T_target!
            for idx in comb:
                chars[idx] = "R"
            add(f"all_{len(named)}", "".join(chars))
    else:
        attempts = 0
        while len(named) < count and attempts < count * 10:
            attempts += 1
            # Force first step 'R' so (U[1], L[0]) in T_target (eliminates U[0]'s fan!)
            rest = ["R"] * (k - 1) + ["U"] * k
            rng.shuffle(rest)
            p = "R" + "".join(rest)
            add(f"rand_{len(named)}", p)

    return named


def build_double_chain_geometry(m: int, two_apices: bool, seed_val: int) -> tuple[list[Point], list[int], list[int], set[Edge]]:
    """Build C(U, L) U {p} (or {p, q}) where p on the left sees ALL of U and L cleanly,
    and if two_apices=True, q on the right also sees ALL of U and L cleanly!"""
    # Use gentle concave curvature so BOTH p (far left) and q (far right) see every vertex!
    # Upper smile U: y = +C + curv*(x_idx - mid)^2 (concave from below -> no U-U chord inside channel)
    # Wait: if U curves UP at BOTH ends, then p on the far left (at y=0) has rays to U[0..m-1]:
    # For p = (-D, 0) to see ALL of U[0..m-1], the slopes y(U[i]) / (D + x(U[i])) must be strictly decreasing
    # OR wait: for U to be concave from below AND all visible from p=(-D, 0), slope can decrease then stay unobstructed
    # as long as U[0..m-1] curves strictly UPWARD (y'' > 0) AND p is below all tangent lines to U!
    # Check: a parabola y = C + a*(x - x_c)^2 has tangent lines at every point; p=(-D, 0) is BELOW all tangent lines
    # iff 0 < C + a*(x - x_c)^2 + 2a*(x - x_c)*(-D - x) for all x in U!
    # For x_c = (m-1)/2, at x = x_max: 2a*(x_max - x_c)*(-D - x_max) < 0, so we need C LARGE enough relative to a*D!
    step = 200
    curv = 6
    C = 18000
    D = 2600
    xs = [int(round((i - (m - 1) / 2.0) * step)) for i in range(m)]
    raw: list[Point] = []
    for i, x in enumerate(xs):
        y = C + curv * (i - (m - 1) // 2) ** 2 * 10 + i * 3
        raw.append((x, y))
    for j, x in enumerate(xs):
        y = -(C + curv * (j - (m - 1) // 2) ** 2 * 10) - j * 5
        raw.append((x + 5, y))
    U = list(range(m))
    L = list(range(m, 2 * m))
    # Left apex p
    raw.append((-D, 11))
    apices = [2 * m]
    if two_apices:
        raw.append((D, -13))
        apices.append(2 * m + 1)

    pts = jitter_to_general_position(raw, seed=seed_val, max_jitter=5)
    ctx = GeometryContext(pts)

    chain_edges = (
        {canon_edge(U[i], U[i + 1]) for i in range(m - 1)}
        | {canon_edge(L[i], L[i + 1]) for i in range(m - 1)}
        | {canon_edge(U[0], L[0]), canon_edge(U[m - 1], L[m - 1])}
    )
    # Build identical exterior triangulation outside C(U, L)
    # (edges strictly outside the channel: not crossing channel interior!)
    t_bot = lattice_path_to_channel_edges(U, L, "U" * (m - 1) + "R" * (m - 1))
    t_top = lattice_path_to_channel_edges(U, L, "R" * (m - 1) + "U" * (m - 1))
    ext = set(ctx.hull_edges) | chain_edges
    # Connect left apex p to U[0], L[0] and right apex q to U[m-1], L[m-1]
    ext.add(canon_edge(apices[0], U[0]))
    ext.add(canon_edge(apices[0], L[0]))
    if two_apices:
        ext.add(canon_edge(apices[1], U[m - 1]))
        ext.add(canon_edge(apices[1], L[m - 1]))
    # Complete exterior greedily (shortest first, never crossing t_bot or t_top)
    by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
    for e in by_len:
        if len(ext | t_bot) == ctx.expected_edge_count:
            break
        if e in ext or e in t_bot or e in t_top:
            continue
        if all(not segments_properly_cross(pts, e, x) for x in ext | t_bot | t_top):
            ext.add(e)
    return pts, U, L, ext


# ---------------------------------------------------------------------------
# Family B: S-Shaped Inflection Chains (Half Concave, Half Convex)
# ---------------------------------------------------------------------------


def generate_scurve_inflection_seeds() -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """S-shaped inflection chains (m = 5, 6, 7, 8): upper and lower chains bend CONCAVE
    on the left half and CONVEX on the right half (cubic S-profile), with bypass vertices
    and happy inflection/end walls."""
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    for m, sv in [(5, 8401), (6, 8402), (7, 8403), (8, 8404)]:
        rng = random.Random(sv)
        raw: list[Point] = []
        U: list[int] = []
        L: list[int] = []
        for i in range(m):
            t = 2.0 * i / (m - 1) - 1.0  # [-1, +1]
            x = int(round(t * 1000))
            # Cubic S-curve: inflection at t=0! Left half t<0 has y''<0 (convex up), right half t>0 has y''>0 (concave up)
            s_off = int(round(320 * (t**3 - 0.35 * t)))
            U.append(len(raw))
            raw.append((x, 420 + s_off + i * 3))
            L.append(len(raw))
            raw.append((x + 15, -420 + s_off - i * 5))
        # Add 2 exterior bypass vertices: one on left concave bay, one on right concave bay!
        p_l = len(raw)
        raw.append((-1250, -80))
        p_r = len(raw)
        raw.append((1250, 90))
        # Plus 2 mid-inflection bay vertices (above right concavity, below left concavity)
        p_top = len(raw)
        raw.append((450, 1050))
        p_bot = len(raw)
        raw.append((-450, -1050))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=9)
        ctx = GeometryContext(pts)

        # Wall edges of S-channel
        walls = (
            {canon_edge(U[i], U[i + 1]) for i in range(m - 1)}
            | {canon_edge(L[i], L[i + 1]) for i in range(m - 1)}
            | {canon_edge(U[0], L[0]), canon_edge(U[m - 1], L[m - 1])}
        )
        mid = m // 2
        inflect_diag = canon_edge(U[mid], L[mid])

        # Variant 1: Lock inflection diagonal + 2 bay wall edges (sparse 3 happy!)
        forced_sparse = {inflect_diag, canon_edge(U[mid - 1], U[mid]), canon_edge(L[mid], L[mid + 1])}
        forced_sparse -= ctx.hull_edges
        t0, t1 = build_max_crossing_pair(ctx, forced_sparse, rng, restarts=10)
        if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
            out.append((f"scurve_inflect_sparse_m{m}", pts, t0, t1))

        # Variant 2: Lock entire S-channel walls (sealing the channel from the 4 bay vertices!)
        forced_walls = walls - ctx.hull_edges
        fl = list(forced_walls)
        if not any(segments_properly_cross(pts, fl[i], fl[j]) for i in range(len(fl)) for j in range(i + 1, len(fl))):
            t0_w, t1_w = build_max_crossing_pair(ctx, forced_walls, rng, restarts=10)
            if t0_w != t1_w and ((t0_w & t1_w) - ctx.hull_edges):
                out.append((f"scurve_inflect_walls_m{m}", pts, t0_w, t1_w))

        # Variant 3: Lock ONLY the single inflection cut (U[mid], L[mid])!
        if inflect_diag not in ctx.hull_edges:
            t0_1, t1_1 = build_max_crossing_pair(ctx, {inflect_diag}, rng, restarts=10)
            if t0_1 != t1_1 and ((t0_1 & t1_1) - ctx.hull_edges):
                out.append((f"scurve_inflect_cut1_m{m}", pts, t0_1, t1_1))

    return out


# ---------------------------------------------------------------------------
# Family C: Double-Chains with 1–2 Interior Steiner Reflex Pins
# ---------------------------------------------------------------------------


def generate_pinned_double_chain_seeds() -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """Double-chains C(U, L) U {p, q} (m = 5, 6, 7) with 1–2 interior Steiner reflex pins
    placed inside the channel, creating pinched/forked reflex bottlenecks."""
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    configs = [
        # (m, n_pins, pin_offsets, seed)
        (5, 1, [(0, 180)], 8601),
        (5, 1, [(-150, -140)], 8602),
        (5, 2, [(-220, 160), (220, -160)], 8603),
        (5, 2, [(-160, 260), (160, 260)], 8604),
        (6, 1, [(0, 200)], 8605),
        (6, 2, [(-260, 180), (260, -180)], 8606),
        (6, 2, [(0, 320), (15, -320)], 8607),
        (7, 1, [(0, 150)], 8608),
        (7, 2, [(-300, 180), (300, -180)], 8609),
    ]
    for m, n_pins, pin_pos, sv in configs:
        rng = random.Random(sv)
        step = 220
        C = 1400
        xs = [int(round((i - (m - 1) / 2.0) * step)) for i in range(m)]
        raw: list[Point] = []
        for i, x in enumerate(xs):
            raw.append((x, C + (x * x) // 900 + i * 3))
        for j, x in enumerate(xs):
            raw.append((x + 7, -(C + (x * x) // 900) - j * 5))
        U = list(range(m))
        L = list(range(m, 2 * m))
        p_l = len(raw)
        raw.append((xs[0] - 900, 13))
        p_r = len(raw)
        raw.append((xs[-1] + 900, -17))
        pins: list[int] = []
        for px, py in pin_pos:
            pins.append(len(raw))
            raw.append((px, py))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=7)
        ctx = GeometryContext(pts)

        walls = (
            {canon_edge(U[i], U[i + 1]) for i in range(m - 1)}
            | {canon_edge(L[i], L[i + 1]) for i in range(m - 1)}
            | {canon_edge(U[0], L[0]), canon_edge(U[m - 1], L[m - 1])}
        )
        mid = m // 2

        # Variant 1: Lock pin anchor edge(s) + entrance (U[0], L[0]) (sparse 2-3 happy edges!)
        forced_pin = {canon_edge(U[0], L[0]), canon_edge(pins[0], U[mid])}
        if n_pins == 2:
            forced_pin.add(canon_edge(pins[1], L[mid]))
        fl = list(forced_pin)
        if not any(segments_properly_cross(pts, fl[i], fl[j]) for i in range(len(fl)) for j in range(i + 1, len(fl))):
            t0, t1 = build_max_crossing_pair(ctx, forced_pin, rng, restarts=10)
            if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
                out.append((f"pinned_dc_m{m}_p{n_pins}_sparse_s{sv}", pts, t0, t1))

        # Variant 2: Lock all channel walls + pin-to-wall bridge!
        forced_w = (walls | {canon_edge(pins[0], U[mid])}) - ctx.hull_edges
        fl2 = list(forced_w)
        if not any(segments_properly_cross(pts, fl2[i], fl2[j]) for i in range(len(fl2)) for j in range(i + 1, len(fl2))):
            t0_w, t1_w = build_max_crossing_pair(ctx, forced_w, rng, restarts=10)
            if t0_w != t1_w and ((t0_w & t1_w) - ctx.hull_edges):
                out.append((f"pinned_dc_m{m}_p{n_pins}_walls_s{sv}", pts, t0_w, t1_w))

    return out


# ---------------------------------------------------------------------------
# Main Single-Threaded Runner
# ---------------------------------------------------------------------------


def freeze_ce(name: str, pts: list[Point], t0: frozenset[Edge], t1: frozenset[Edge], ell: int, tris: list[frozenset[Edge]]) -> Path:
    out = Path(f"artifacts/witness_raw_{int(time.time())}_asymdc.json")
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


def main() -> int:
    parser = argparse.ArgumentParser(description="Single-threaded Asymmetric Double-Chain, S-Curve, and Pinned DC probe.")
    parser.add_argument("--out", type=Path, default=Path("artifacts/seeds_doublechain_asym.json"))
    args = parser.parse_args()

    t_start = time.time()
    rng = random.Random(202636)
    saved_seeds: list[dict] = []
    total_tested = 0
    ge5_total = 0
    crit_nt_total = 0
    crit_unent_total = 0

    # --- PART 1: Asymmetric Double-Chain C(U,L) U {p} and {p, q} (m = 5, 6, 7, 8) ---
    print("=== PART 1: Asymmetric Double-Chain T_bot -> diverse T_target (m = 5, 6, 7, 8) ===")
    for m, n_targets in [(5, 50), (6, 110), (7, 110), (8, 80)]:
        for two_apices in (False, True):
            ap_tag = "pq" if two_apices else "p"
            pts, U, L, ext = build_double_chain_geometry(m, two_apices, seed_val=8300 + m * 10 + int(two_apices))
            ctx = GeometryContext(pts)
            t_bot_in = lattice_path_to_channel_edges(U, L, "U" * (m - 1) + "R" * (m - 1))
            t0 = frozenset(ext | t_bot_in)
            assert ctx.validate_triangulation(t0)[0]

            paths = sample_diverse_lattice_paths(m, n_targets, rng)
            fam_ge5 = 0
            fam_crit = 0
            fam_unent = 0
            max_ell = 0

            for ptag, pstr in paths:
                t1_in = lattice_path_to_channel_edges(U, L, pstr)
                t1 = frozenset(ext | t1_in)
                if t1 == t0:
                    continue
                total_tested += 1
                # Quick lower bound via SAT_free(4): skip all ell* <= 4 in ONE SAT call!
                r4 = solve_sat_depth(ctx, t0, t1, 4, preserve_happy=False, verify_model=False)
                if r4.sat:
                    continue
                ell, rf = exact_parallel_distance_sat(ctx, t0, t1, preserve_happy=False, max_depth=14)
                ge5_total += 1
                fam_ge5 += 1
                max_ell = max(max_ell, ell)

                # First test SAT_happy(ell) directly!
                rh = solve_sat_depth(ctx, t0, t1, ell, preserve_happy=True, verify_model=False)
                if not rh.sat:
                    assert rf.triangulations is not None
                    ce_p = freeze_ce(f"asym_dc_m{m}_{ap_tag}_{ptag}", pts, t0, t1, ell, rf.triangulations)
                    print(f"  [!!! COUNTEREXAMPLE !!!] asym_dc_m{m}_{ap_tag}_{ptag} n={ctx.n} ell={ell} -> {ce_p}")
                    return 0

                # Run exact crit_unentailed check on a sample of high-ell targets (every structured + 1st 12 random per config)
                if not ptag.startswith("rand_") or fam_ge5 <= 18:
                    _, cnt, cun, _ = eval_crit_unentailed(ctx, t0, t1, ell)
                    if cnt > 0:
                        fam_crit += 1
                        crit_nt_total += 1
                    if cun > 0:
                        fam_unent += 1
                        crit_unent_total += 1
                        print(f"  [UNENTAILED!!] asym_dc_m{m}_{ap_tag}_{ptag} n={ctx.n} ell={ell} crit_nt={cnt} crit_unent={cun}")
                        saved_seeds.append(make_seed_record(f"asym_dc_m{m}_{ap_tag}_{ptag}", pts, t0, t1))
                    elif cnt > 0 and len(saved_seeds) < 60:
                        saved_seeds.append(make_seed_record(f"asym_dc_m{m}_{ap_tag}_{ptag}", pts, t0, t1))

            print(
                f"  m={m} ({ap_tag:2s}, n={ctx.n:2d}): tested={len(paths):3d}, "
                f"ell>=5: {fam_ge5:3d} (max_ell={max_ell:2d}), crit_nt={fam_crit}, crit_unent={fam_unent}"
            )

    # --- PART 2: S-Curve Inflection Chains + Pinned Double-Chains ---
    print("\n=== PART 2: S-Curve Inflection Chains & Interior-Steiner-Pinned Double-Chains ===")
    extra_insts = generate_scurve_inflection_seeds() + generate_pinned_double_chain_seeds()
    for name, pts, t0, t1 in extra_insts:
        ctx = GeometryContext(pts)
        total_tested += 1
        r4 = solve_sat_depth(ctx, t0, t1, 4, preserve_happy=False, verify_model=False)
        if r4.sat:
            continue
        ell, rf = exact_parallel_distance_sat(ctx, t0, t1, preserve_happy=False, max_depth=14)
        ge5_total += 1
        is_ce, cnt, cun, core_est = eval_crit_unentailed(ctx, t0, t1, ell)
        if is_ce:
            assert rf.triangulations is not None
            ce_p = freeze_ce(name, pts, t0, t1, ell, rf.triangulations)
            print(f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} ell={ell} -> {ce_p}")
            return 0
        if cnt > 0:
            crit_nt_total += 1
        if cun > 0:
            crit_unent_total += 1
        tag = "UNENT!!" if cun > 0 else ("CRIT   " if cnt > 0 else "ell>=5 ")
        print(f"  [{tag}] {name:34s} n={ctx.n:2d} h={ctx.h:2d} ell={ell:2d} crit_nt={cnt} crit_unent={cun}")
        if cun > 0 or cnt > 0 or ell >= 6:
            saved_seeds.append(make_seed_record(name, pts, t0, t1))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(saved_seeds, indent=2) + "\n", encoding="utf-8")
    print(
        f"\nDone in {time.time() - t_start:.1f}s: total_tested={total_tested}, "
        f"ell>=5: {ge5_total}, crit_nontriv>=1: {crit_nt_total}, "
        f"crit_unentailed>=1: {crit_unent_total}, CEs=0, saved {len(saved_seeds)} seeds -> {args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
