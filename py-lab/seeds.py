#!/usr/bin/env python3
"""Parametric non-convex geometric seed generators for Conjecture 3
(Parallel-Flip Happy Edge Conjecture for Planar Triangulations, SoCG 2026).

All coordinates and geometric checks use exact arbitrary-precision Python `int`.
Every exported seed is strictly validated for:
  1. Strict general position (no 3 collinear, no duplicate points)
  2. Valid planar triangulations `t0` and `t_target`
  3. Canonical edges `[u, v]` with `0 <= u < v < n`
  4. At least 1 interior happy edge `(t0 & t_target) - hull_edges`

Exports JSON batch to `artifacts/seeds_tier_a.json` (shared schema with `rust-hunter`).
"""

from __future__ import annotations

import argparse
import json
import math
import random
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


# ---------------------------------------------------------------------------
# Exact Integer General-Position Perturbation & Triangulation Helpers
# ---------------------------------------------------------------------------


def jitter_to_general_position(
    raw_points: Sequence[Point],
    seed: int,
    max_jitter: int = 7,
) -> list[Point]:
    """Deterministically apply tiny integer perturbations if needed so all triples
    have nonzero exact `orient2d` while preserving the intended macro geometry."""
    rng = random.Random(seed)
    pts = [tuple(p) for p in raw_points]
    ok, _ = check_general_position(pts)
    if ok:
        return pts

    # Apply tiny deterministic integer nudges to break accidental collinearities
    for attempt in range(200):
        cand: list[Point] = []
        scale = max_jitter + (attempt // 40) * 3
        for idx, (x, y) in enumerate(raw_points):
            dx = rng.randint(-scale, scale)
            dy = rng.randint(-scale, scale)
            cand.append((x + dx, y + dy))
        ok, _ = check_general_position(cand)
        if ok:
            return cand
    raise RuntimeError(f"Failed to jitter {len(raw_points)} points into general position")


def complete_triangulation_with_forced(
    ctx: GeometryContext,
    forced_edges: set[Edge],
    forbidden_edges: set[Edge] | None = None,
    edge_order: Sequence[Edge] | None = None,
) -> frozenset[Edge]:
    """Greedily extend a pairwise non-crossing set of `forced_edges` (plus hull edges)
    into a valid maximal planar triangulation using exact integer crossing checks."""
    chosen: list[Edge] = list(ctx.hull_edges)
    chosen_set: set[Edge] = set(chosen)

    for fe in sorted(forced_edges):
        if fe in chosen_set:
            continue
        if any(segments_properly_cross(ctx.points, fe, ce) for ce in chosen):
            raise ValueError(f"Forced edge {fe} crosses existing forced/hull edge")
        chosen.append(fe)
        chosen_set.add(fe)

    forb = forbidden_edges or set()
    candidates = list(edge_order) if edge_order is not None else list(ctx.all_edges)

    # First pass: avoid forbidden edges (e.g. edges from the other triangulation)
    for e in candidates:
        if len(chosen) == ctx.expected_edge_count:
            break
        if e in chosen_set or e in forb:
            continue
        if all(not segments_properly_cross(ctx.points, e, ce) for ce in chosen):
            chosen.append(e)
            chosen_set.add(e)

    # Fallback pass if forced constraints require using a forbidden edge
    if len(chosen) < ctx.expected_edge_count:
        for e in candidates:
            if len(chosen) == ctx.expected_edge_count:
                break
            if e in chosen_set:
                continue
            if all(not segments_properly_cross(ctx.points, e, ce) for ce in chosen):
                chosen.append(e)
                chosen_set.add(e)

    tri = frozenset(chosen)
    ok, msg, _ = ctx.validate_triangulation(tri)
    if not ok:
        raise ValueError(f"Completed triangulation invalid: {msg}")
    return tri


def flip_steps_from_triangulation(
    ctx: GeometryContext,
    t_start: frozenset[Edge],
    locked_edges: frozenset[Edge],
    num_rounds: int,
    rng: random.Random,
    avoid_edges: frozenset[Edge] = frozenset(),
) -> frozenset[Edge]:
    """Perform `num_rounds` maximal random triangle-disjoint parallel flips away from
    `t_start` while preserving `locked_edges` (useful for crafting high-distance pairs
    with controlled interior happy diagonals)."""
    curr = t_start
    for _ in range(num_rounds):
        ok, msg, edge_tris = ctx.validate_triangulation(curr)
        assert ok, msg
        flippable: list[tuple[Edge, Edge, tuple[int, int, int], tuple[int, int, int]]] = []
        for e in sorted(curr):
            if e in ctx.hull_edges or e in locked_edges:
                continue
            t1, t2 = edge_tris[e]
            u, v = e
            o1 = (set(t1) - {u, v}).pop()
            o2 = (set(t2) - {u, v}).pop()
            ne = canon_edge(o1, o2)
            if (e, ne) in ctx.flip_lookup:
                flippable.append((e, ne, t1, t2))
        if not flippable:
            break
        # Prefer flips that move away from avoid_edges
        rng.shuffle(flippable)
        flippable.sort(key=lambda item: (item[1] in avoid_edges, item[0] not in avoid_edges))
        used_tris: set[tuple[int, int, int]] = set()
        rem: set[Edge] = set()
        add: set[Edge] = set()
        for oe, ne, t1, t2 in flippable:
            if t1 not in used_tris and t2 not in used_tris:
                used_tris.add(t1)
                used_tris.add(t2)
                rem.add(oe)
                add.add(ne)
        if not rem:
            break
        curr = (curr - rem) | add
    return curr


def edge_length_sq(pts: Sequence[Point], e: Edge) -> int:
    dx = pts[e[0]][0] - pts[e[1]][0]
    dy = pts[e[0]][1] - pts[e[1]][1]
    return dx * dx + dy * dy


def total_proper_crossings(
    points: Sequence[Point],
    t0: frozenset[Edge],
    t1: frozenset[Edge],
) -> int:
    """Count total proper edge crossings between t0 and t1."""
    count = 0
    for e1 in t1:
        if e1 in t0:
            continue
        for e0 in t0:
            if segments_properly_cross(points, e1, e0):
                count += 1
    return count


def build_max_crossing_pair(
    ctx: GeometryContext,
    forced_happy: set[Edge],
    rng: random.Random,
    t0_init: frozenset[Edge] | None = None,
    restarts: int = 8,
) -> tuple[frozenset[Edge], frozenset[Edge]]:
    """Construct (t0, t1) containing `forced_happy` while maximizing proper edge crossings
    between t0 \\ forced_happy and t1 \\ forced_happy (and minimizing extra unintended happy edges)."""
    pts = ctx.points
    # Precompute edges not crossing forced_happy
    allowed = [
        e
        for e in ctx.all_edges
        if e not in forced_happy
        and e not in ctx.hull_edges
        and all(not segments_properly_cross(pts, e, fh) for fh in forced_happy)
    ]

    if t0_init is None:
        # Build t0 preferring long interior chords that cross many other allowed edges!
        cross_deg = {
            e: sum(1 for o in allowed if o != e and segments_properly_cross(pts, e, o))
            for e in allowed
        }
        order0 = sorted(allowed, key=lambda e: (-cross_deg[e], -edge_length_sq(pts, e)))
        t0 = complete_triangulation_with_forced(ctx, forced_happy, edge_order=order0)
    else:
        t0 = t0_init

    # Score candidate edges for t1 by how many edges of t0 they cross!
    t0_cross = {
        e: sum(1 for e0 in t0 if segments_properly_cross(pts, e, e0))
        for e in allowed
    }

    best_t1: frozenset[Edge] | None = None
    best_score = (-1, -1)

    for r in range(restarts):
        # Mix deterministic max-crossing order with randomized tie-breaking
        if r == 0:
            order1 = sorted(allowed, key=lambda e: (-t0_cross[e], e in t0, -edge_length_sq(pts, e)))
        else:
            order1 = sorted(
                allowed,
                key=lambda e: (-(t0_cross[e] * 4 + rng.randint(0, 6)), e in t0),
            )
        cand = complete_triangulation_with_forced(
            ctx, forced_happy, forbidden_edges=t0 - forced_happy, edge_order=order1
        )
        # Hill-climb via parallel flips that increase crossings with t0 (keeping forced_happy locked)
        curr = cand
        curr_cross = total_proper_crossings(pts, t0, curr)
        for _ in range(8):
            ok, _, edge_tris = ctx.validate_triangulation(curr)
            assert ok
            improving: list[tuple[int, Edge, Edge, tuple[int, int, int], tuple[int, int, int]]] = []
            for e in sorted(curr):
                if e in ctx.hull_edges or e in forced_happy:
                    continue
                t1_f, t2_f = edge_tris[e]
                u, v = e
                o1 = (set(t1_f) - {u, v}).pop()
                o2 = (set(t2_f) - {u, v}).pop()
                ne = canon_edge(o1, o2)
                if (e, ne) not in ctx.flip_lookup:
                    continue
                delta = t0_cross.get(ne, 0) - t0_cross.get(e, 0)
                if delta > 0 or (delta == 0 and e in t0 and ne not in t0):
                    improving.append((delta + (2 if e in t0 else 0), e, ne, t1_f, t2_f))
            if not improving:
                break
            improving.sort(reverse=True)
            used: set[tuple[int, int, int]] = set()
            rem: set[Edge] = set()
            add: set[Edge] = set()
            for _, oe, ne, t1_f, t2_f in improving:
                if t1_f not in used and t2_f not in used:
                    used.add(t1_f)
                    used.add(t2_f)
                    rem.add(oe)
                    add.add(ne)
            if not rem:
                break
            nxt = (curr - rem) | add
            nxt_cross = total_proper_crossings(pts, t0, nxt)
            if nxt_cross >= curr_cross:
                curr = nxt
                curr_cross = nxt_cross
            else:
                break

        extra_happy = len(((t0 & curr) - ctx.hull_edges) - forced_happy)
        score = (curr_cross, -extra_happy)
        if curr != t0 and score > best_score:
            best_score = score
            best_t1 = curr

    assert best_t1 is not None
    return t0, best_t1


def make_seed_record(
    name: str,
    points: Sequence[Point],
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
) -> dict:
    """Strictly validate and serialize a seed into the shared JSON schema."""
    ctx = GeometryContext(points)
    ok0, msg0, _ = ctx.validate_triangulation(t0)
    if not ok0:
        raise ValueError(f"Seed {name}: invalid t0: {msg0}")
    ok1, msg1, _ = ctx.validate_triangulation(t_target)
    if not ok1:
        raise ValueError(f"Seed {name}: invalid t_target: {msg1}")
    if t0 == t_target:
        raise ValueError(f"Seed {name}: t0 == t_target")
    interior_happy = (t0 & t_target) - ctx.hull_edges
    if not interior_happy:
        raise ValueError(f"Seed {name}: must have at least 1 interior happy edge")

    return {
        "name": name,
        "points": [[int(x), int(y)] for x, y in points],
        "t0": [[u, v] for u, v in sorted(t0)],
        "t_target": [[u, v] for u, v in sorted(t_target)],
    }


# ---------------------------------------------------------------------------
# Family 1: Hernando-Hurtado-Noy / Lubiw-Pathak Funnel Gadgets & Variants
# ---------------------------------------------------------------------------


def generate_hhn_funnel_seeds() -> list[dict]:
    """Classical sequential happy-edge counterexample funnels (concave upper & lower
    chains opening toward 1 or 2 auxiliary apex vertices behind entrance happy edge h),
    plus perturbed, twin-glued, and asymmetric makespan-serialized variants."""
    seeds: list[dict] = []

    # 1a. Classic single-apex funnels m = 3, 4, 5, 6 (n = 9..15)
    # Upper chain U[0..m] concave from below, lower chain L[0..m] concave from above,
    # apex w_left sees every U[i] and L[j] across happy entrance edge h = (U[0], L[0]).
    for m, curv, d_left in [(3, 18, 4000), (4, 14, 5000), (5, 10, 6000), (6, 8, 8000)]:
        c = 4000
        step = 180
        raw_pts: list[Point] = []
        for i in range(m + 1):
            raw_pts.append((i * step, c + curv * (m - i) ** 2 + i * 3))
        for j in range(m + 1):
            raw_pts.append((j * step + 5, -(c + curv * (m - j) ** 2) - j * 5))
        raw_pts.append((-d_left, 11))  # apex w_left

        pts = jitter_to_general_position(raw_pts, seed=100 + m)
        ctx = GeometryContext(pts)
        U = list(range(m + 1))
        L = list(range(m + 1, 2 * m + 2))
        wl = 2 * m + 2

        chain_edges = (
            {canon_edge(U[i], U[i + 1]) for i in range(m)}
            | {canon_edge(L[i], L[i + 1]) for i in range(m)}
            | {canon_edge(U[0], L[0]), canon_edge(U[m], L[m]), canon_edge(wl, U[0]), canon_edge(wl, L[0])}
        )
        t0_in = {canon_edge(U[0], L[j]) for j in range(1, m + 1)} | {
            canon_edge(U[i], L[m]) for i in range(1, m)
        }
        t1_in = {canon_edge(L[0], U[i]) for i in range(1, m + 1)} | {
            canon_edge(L[j], U[m]) for j in range(1, m)
        }

        # Complete exterior identically for T0 and T1
        ext = set(ctx.hull_edges) | chain_edges
        for e in ctx.all_edges:
            if e in ext or e in t0_in or e in t1_in:
                continue
            if len(ext | t0_in) == ctx.expected_edge_count:
                break
            if all(not segments_properly_cross(pts, e, x) for x in ext | t0_in | t1_in):
                ext.add(e)

        t0 = frozenset(ext | t0_in)
        t1 = frozenset(ext | t1_in)
        seeds.append(make_seed_record(f"hhn_funnel_m{m}", pts, t0, t1))

        # 1b. Variant with ONLY entrance h=(U[0], L[0]) + chain happy, while exterior pockets differ
        # slightly AND a second apex vertex behind h creates a 2-vertex convex chamber behind h!
        raw_pts2 = list(raw_pts) + [(-d_left // 2, 1600), (-d_left // 2 + 13, -1600)]
        pts2 = jitter_to_general_position(raw_pts2, seed=200 + m)
        ctx2 = GeometryContext(pts2)
        w_top_l, w_bot_l = wl + 1, wl + 2
        forced_common = (
            {canon_edge(U[i], U[i + 1]) for i in range(m)}
            | {canon_edge(L[i], L[i + 1]) for i in range(m)}
            | {canon_edge(U[0], L[0]), canon_edge(U[m], L[m])}
        )
        # In T0, chamber behind h leans one way (w_top_l connected to L[0]); in T1, opposite way!
        c0 = {canon_edge(w_top_l, U[0]), canon_edge(w_top_l, L[0]), canon_edge(w_top_l, w_bot_l)}
        c1 = {canon_edge(w_bot_l, U[0]), canon_edge(w_bot_l, L[0]), canon_edge(w_top_l, w_bot_l)}
        # Use shortest-first order outside so triangles stay tight around the chamber
        by_len = sorted(ctx2.all_edges, key=lambda e: edge_length_sq(pts2, e))
        t0_v2 = complete_triangulation_with_forced(ctx2, forced_common | t0_in | c0, forbidden_edges=t1_in, edge_order=by_len)
        t1_v2 = complete_triangulation_with_forced(ctx2, forced_common | t1_in | c1, forbidden_edges=t0_in, edge_order=by_len)
        seeds.append(make_seed_record(f"hhn_funnel_chamber_m{m}", pts2, t0_v2, t1_v2))

    # 1c. Twin-glued asymmetric funnels across a central bottleneck happy edge h = (u_c, l_c)
    # Left funnel (mL) and right funnel (mR) open TOWARD EACH OTHER through the central waist h,
    # with perturbed coordinates to break mirror symmetry and encourage cross-waist shortcuts!
    for mL, mR, tag in [(3, 3, "sym3"), (3, 4, "asym34"), (4, 4, "sym4"), (4, 5, "asym45")]:
        c_mid = 2600
        step = 180
        curv = 12
        raw_pts = []
        # Central waist: u_c = 0, l_c = 1
        raw_pts.append((0, c_mid))
        raw_pts.append((7, -c_mid))
        # Left upper & lower arms going left (narrowing slightly toward left, curving concave from inside)
        UL = [0]
        LL = [1]
        for i in range(1, mL + 1):
            x = -i * step
            # Concave from inside: y drops slower or curves upward at outer ends
            y_u = c_mid - i * 260 + curv * (i * i) + i * 3
            y_l = -(c_mid - i * 260 + curv * (i * i)) - i * 5
            UL.append(len(raw_pts))
            raw_pts.append((x, y_u))
            LL.append(len(raw_pts))
            raw_pts.append((x - 5, y_l))
        # Right upper & lower arms going right
        UR = [0]
        LR = [1]
        for i in range(1, mR + 1):
            x = i * step
            y_u = c_mid - i * 240 + curv * (i * i) + i * 4
            y_l = -(c_mid - i * 240 + curv * (i * i)) - i * 2
            UR.append(len(raw_pts))
            raw_pts.append((x, y_u))
            LR.append(len(raw_pts))
            raw_pts.append((x + 9, y_l))

        pts = jitter_to_general_position(raw_pts, seed=300 + mL * 10 + mR)
        ctx = GeometryContext(pts)
        h_mid = canon_edge(0, 1)

        # Force central happy edge h_mid and both arm boundary chains
        forced = {h_mid}
        for i in range(mL):
            forced.add(canon_edge(UL[i], UL[i + 1]))
            forced.add(canon_edge(LL[i], LL[i + 1]))
        forced.add(canon_edge(UL[mL], LL[mL]))
        for i in range(mR):
            forced.add(canon_edge(UR[i], UR[i + 1]))
            forced.add(canon_edge(LR[i], LR[i + 1]))
        forced.add(canon_edge(UR[mR], LR[mR]))

        # Inside left arm: opposite fans between T0 and T1
        t0_L = {canon_edge(UL[0], LL[j]) for j in range(1, mL + 1)} | {
            canon_edge(UL[i], LL[mL]) for i in range(1, mL)
        }
        t1_L = {canon_edge(LL[0], UL[i]) for i in range(1, mL + 1)} | {
            canon_edge(LL[j], UL[mL]) for j in range(1, mL)
        }
        # Inside right arm: opposite fans (oriented so waist quad (0, LL[1], 1, UR[1]) or similar is convex!)
        t0_R = {canon_edge(LR[0], UR[i]) for i in range(1, mR + 1)} | {
            canon_edge(LR[j], UR[mR]) for j in range(1, mR)
        }
        t1_R = {canon_edge(UR[0], LR[j]) for j in range(1, mR + 1)} | {
            canon_edge(UR[i], LR[mR]) for i in range(1, mR)
        }

        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        t0 = complete_triangulation_with_forced(ctx, forced | t0_L | t0_R, forbidden_edges=t1_L | t1_R, edge_order=by_len)
        t1 = complete_triangulation_with_forced(ctx, forced | t1_L | t1_R, forbidden_edges=t0_L | t0_R, edge_order=by_len)
        seeds.append(make_seed_record(f"hhn_twin_glued_{tag}", pts, t0, t1))

        # Also a variant where ONLY h_mid is kept happy (unlocking chain edges via differing outer triangulations!)
        rng = random.Random(350 + mL * 10 + mR)
        # Build T0/T1 with forced h_mid only, then flip outer pocket edges differently
        t0_min = flip_steps_from_triangulation(ctx, t0, locked_edges=frozenset({h_mid}), num_rounds=2, rng=rng, avoid_edges=t1)
        t1_min = flip_steps_from_triangulation(ctx, t1, locked_edges=frozenset({h_mid}), num_rounds=2, rng=rng, avoid_edges=t0_min)
        if t0_min != t1_min and ((t0_min & t1_min) - ctx.hull_edges):
            seeds.append(make_seed_record(f"hhn_twin_unlocked_outer_{tag}", pts, t0_min, t1_min))

    return seeds


# ---------------------------------------------------------------------------
# Family 2: Pinched Hourglasses with 1–2 Central Bottleneck Happy Edges
# ---------------------------------------------------------------------------


def generate_pinched_hourglass_seeds() -> list[dict]:
    """Pinched hourglass point sets: two concave-walled wings or chambers joined across
    1 or 2 central happy edges, with high-distance triangulation pairs engineered to
    have ell* >= 4 and flippable happy-quad boundary edges."""
    seeds: list[dict] = []

    configs = [
        # (name_tag, n_left_arc, n_right_arc, waist_edges, pinch_ratio, seed)
        ("single_waist_k4", 4, 4, 1, 180, 401),
        ("single_waist_k5", 5, 5, 1, 160, 402),
        ("single_waist_asym46", 4, 6, 1, 170, 403),
        ("single_waist_k6", 6, 6, 1, 150, 404),
        ("double_waist_k4", 4, 4, 2, 160, 405),
        ("double_waist_k5", 5, 5, 2, 150, 406),
        ("double_waist_asym56", 5, 6, 2, 140, 407),
    ]

    for tag, kL, kR, waist_edges, pinch_y, seed_val in configs:
        rng = random.Random(seed_val)
        raw_pts: list[Point] = []
        # Central waist vertices
        if waist_edges == 1:
            # 2 waist vertices: top w_top = 0, bottom w_bot = 1 -> happy edge (0, 1)
            raw_pts.append((0, pinch_y))
            raw_pts.append((13, -pinch_y))
            happy_targets = [canon_edge(0, 1)]
        else:
            # 3 waist vertices: top 0, mid 1, bot 2 -> two collinear-ish (slight zig) happy edges (0,1), (1,2)
            raw_pts.append((-15, pinch_y * 2))
            raw_pts.append((25, 17))
            raw_pts.append((-11, -pinch_y * 2))
            happy_targets = [canon_edge(0, 1), canon_edge(1, 2)]

        # Left chamber: concave/convex mixed crescent arc curving around (-R, 0)
        # Put an outer convex shell on the left AND 2 inner reflex "teeth" near the waist!
        for i in range(kL):
            ang = math.pi * (0.62 + 0.76 * i / max(1, kL - 1))  # 112 deg .. 248 deg
            rad = 900 + (120 if i % 2 == 0 else -110)
            x = int(round(-280 + rad * math.cos(ang)))
            y = int(round(rad * math.sin(ang)))
            raw_pts.append((x, y))

        # Right chamber: arc around (+R, 0) with staggered radii creating reflex pockets
        for j in range(kR):
            ang = math.pi * (-0.38 + 0.76 * j / max(1, kR - 1))  # -68 deg .. +68 deg
            rad = 920 + (130 if j % 2 == 1 else -120)
            x = int(round(280 + rad * math.cos(ang)))
            y = int(round(rad * math.sin(ang)))
            raw_pts.append((x, y))

        pts = jitter_to_general_position(raw_pts, seed=seed_val)
        ctx = GeometryContext(pts)
        forced_happy = set(happy_targets)

        # Build two maximally distant triangulations both containing forced_happy:
        # T0 uses shortest-edge-first greedy completion; T1 uses longest-edge-first + random flips!
        by_short = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        by_long = list(reversed(by_short))

        t0 = complete_triangulation_with_forced(ctx, forced_happy, edge_order=by_short)
        t1 = complete_triangulation_with_forced(ctx, forced_happy, forbidden_edges=t0 - forced_happy, edge_order=by_long)

        # Push t1 even further away inside the locked-happy flip graph
        t1_far = flip_steps_from_triangulation(
            ctx, t1, locked_edges=frozenset(forced_happy), num_rounds=6, rng=rng, avoid_edges=t0
        )
        if t1_far != t0 and ((t0 & t1_far) - ctx.hull_edges):
            t1 = t1_far

        seeds.append(make_seed_record(f"hourglass_{tag}", pts, t0, t1))

        # Second pair on the same geometry: reverse diagonal orientation (slope-sorted vs anti-slope)
        by_slope_pos = sorted(
            ctx.all_edges,
            key=lambda e: (pts[e[1]][1] - pts[e[0]][1]) * (pts[e[1]][0] - pts[e[0]][0]),
        )
        by_slope_neg = list(reversed(by_slope_pos))
        t0_b = complete_triangulation_with_forced(ctx, forced_happy, edge_order=by_slope_pos)
        t1_b = complete_triangulation_with_forced(
            ctx, forced_happy, forbidden_edges=t0_b - forced_happy, edge_order=by_slope_neg
        )
        if t0_b != t1_b and ((t0_b & t1_b) - ctx.hull_edges):
            seeds.append(make_seed_record(f"hourglass_{tag}_antislope", pts, t0_b, t1_b))

    return seeds


# ---------------------------------------------------------------------------
# Family 3: Double-Chains with Window Pockets & Nested Reflex Shells
# ---------------------------------------------------------------------------


def generate_double_chain_and_shell_seeds() -> list[dict]:
    """(a) Double-chains with mid-chain window pockets (1-2 happy window edges).
    (b) Nested concentric reflex/convex shells with 1-3 radial happy spokes."""
    seeds: list[dict] = []

    # 3a. Mid-window double chain: U and L concave chains with a close-in window vertex w
    # just above the central edge (U[k], U[k+1]) and/or below (L[k], L[k+1]), plus variants
    # where ONLY the window edge(s) and 1-2 anchor diagonals are forced happy.
    for k in (1, 2, 3):
        C = 60000
        xs_u = [-(220 + 90 * (k - i)) for i in range(k + 1)] + [220 + 90 * i for i in range(k + 1)]
        xs_l = [-(200 + 80 * (k - i)) for i in range(k + 1)] + [200 + 80 * i for i in range(k + 1)]
        m = len(xs_u) - 1
        raw_pts: list[Point] = []
        for i, x in enumerate(xs_u):
            raw_pts.append((x, C + (x * x) // 10 + i * 3))
        for j, x in enumerate(xs_l):
            raw_pts.append((x + 5, -(C + (x * x) // 10) - j * 5))
        wt = len(raw_pts)
        raw_pts.append((7, C + (220 * 220) // 10 + 90))
        wb = len(raw_pts)
        raw_pts.append((-9, -(C + (200 * 200) // 10) - 90))

        pts = jitter_to_general_position(raw_pts, seed=500 + k)
        ctx = GeometryContext(pts)
        U = list(range(m + 1))
        L = list(range(m + 1, 2 * m + 2))

        mid_u = canon_edge(U[k], U[k + 1])
        mid_l = canon_edge(L[k], L[k + 1])

        # Variant 1: entire channel boundary locked, opposite double-chain fans inside
        forced_all = (
            {canon_edge(U[i], U[i + 1]) for i in range(m)}
            | {canon_edge(L[i], L[i + 1]) for i in range(m)}
            | {canon_edge(U[0], L[0]), canon_edge(U[m], L[m])}
            | {canon_edge(wt, U[k]), canon_edge(wt, U[k + 1]), canon_edge(wb, L[k]), canon_edge(wb, L[k + 1])}
        )
        t0_in = {canon_edge(U[0], L[j]) for j in range(1, m + 1)} | {
            canon_edge(U[i], L[m]) for i in range(1, m)
        }
        t1_in = {canon_edge(L[0], U[i]) for i in range(1, m + 1)} | {
            canon_edge(L[j], U[m]) for j in range(1, m)
        }
        by_len = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        t0 = complete_triangulation_with_forced(ctx, forced_all | t0_in, forbidden_edges=t1_in, edge_order=by_len)
        t1 = complete_triangulation_with_forced(ctx, forced_all | t1_in, forbidden_edges=t0_in, edge_order=by_len)
        seeds.append(make_seed_record(f"double_chain_midwin_k{k}", pts, t0, t1))

        # Variant 2: ONLY the two central window edges mid_u, mid_l are locked happy;
        # perturb both T0 and T1 away from each other while keeping mid_u, mid_l happy!
        rng = random.Random(550 + k)
        locked = frozenset({mid_u, mid_l})
        t0_w = flip_steps_from_triangulation(ctx, t0, locked_edges=locked, num_rounds=3, rng=rng, avoid_edges=t1)
        t1_w = flip_steps_from_triangulation(ctx, t1, locked_edges=locked, num_rounds=3, rng=rng, avoid_edges=t0_w)
        if t0_w != t1_w and ((t0_w & t1_w) - ctx.hull_edges):
            seeds.append(make_seed_record(f"double_chain_freewall_k{k}", pts, t0_w, t1_w))

    # 3b. Nested concentric shells (outer convex ring + inner rotated ring, n = 10..18)
    # Lock 1, 2, or 3 radial happy "spokes" connecting outer[i] to inner[i];
    # T0 twists diagonals CW around the annulus while T1 twists diagonals CCW!
    for n_outer, n_inner, num_spokes, seed_val in [
        (5, 5, 1, 601),
        (5, 5, 2, 602),
        (6, 5, 1, 603),
        (6, 6, 2, 604),
        (7, 6, 2, 605),
        (7, 7, 3, 606),
        (8, 7, 2, 607),
    ]:
        R_out = 1200
        R_in = 520
        raw_pts = []
        for i in range(n_outer):
            ang = 2.0 * math.pi * i / n_outer + 0.03
            raw_pts.append((int(round(R_out * math.cos(ang))), int(round(R_out * math.sin(ang)))))
        for j in range(n_inner):
            ang = 2.0 * math.pi * (j + 0.35) / n_inner + 0.07
            # Slight radial modulation makes inner shell non-uniform
            r = R_in + (75 if j % 2 == 0 else -65)
            raw_pts.append((int(round(r * math.cos(ang))), int(round(r * math.sin(ang)))))

        pts = jitter_to_general_position(raw_pts, seed=seed_val)
        ctx = GeometryContext(pts)
        outer = list(range(n_outer))
        inner = list(range(n_outer, n_outer + n_inner))

        # Choose `num_spokes` well-spaced radial happy edges (outer[s], inner[s_in])
        spokes: set[Edge] = set()
        for s in range(num_spokes):
            oi = (s * n_outer) // num_spokes
            ii = (s * n_inner) // num_spokes
            cand = canon_edge(outer[oi], inner[ii])
            if all(not segments_properly_cross(pts, cand, ex) for ex in spokes):
                spokes.add(cand)

        # Build CW-leaning annulus T0 and CCW-leaning annulus T1 sharing `spokes`
        # Inner ring edges (optional: keep unlocked in one variant, locked in another)
        inner_ring = {canon_edge(inner[j], inner[(j + 1) % n_inner]) for j in range(n_inner)}

        # Sort edges by signed cross product relative to radial direction (CW vs CCW swirl!)
        def swirl_key(e: Edge, sign: int) -> tuple[int, int]:
            u, v = e
            # Cross product p_u x p_v measures angular swirl direction
            cross = pts[u][0] * pts[v][1] - pts[u][1] * pts[v][0]
            # Prefer edges connecting outer-to-inner with chosen swirl sign, then shorter edges
            is_mixed = 0 if ((u < n_outer) != (v < n_outer)) else 1
            return (is_mixed, sign * abs(cross) if (sign * cross < 0) else 10**12, edge_length_sq(pts, e))

        # Simpler deterministic ordering: angle-offset edges CW vs CCW around the annulus
        cw_forced = set(spokes) | inner_ring
        ccw_forced = set(spokes) | inner_ring
        for i in range(n_outer):
            j_cw = (i * n_inner) // n_outer
            j_ccw = (j_cw + 1) % n_inner
            e_cw = canon_edge(outer[i], inner[j_cw])
            e_ccw = canon_edge(outer[i], inner[j_ccw])
            if all(not segments_properly_cross(pts, e_cw, x) for x in cw_forced):
                cw_forced.add(e_cw)
            if all(not segments_properly_cross(pts, e_ccw, x) for x in ccw_forced):
                ccw_forced.add(e_ccw)

        by_short = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        by_long = list(reversed(by_short))
        t0 = complete_triangulation_with_forced(ctx, cw_forced, forbidden_edges=ccw_forced - spokes, edge_order=by_short)
        t1 = complete_triangulation_with_forced(ctx, ccw_forced, forbidden_edges=t0 - spokes, edge_order=by_long)

        # Also push t0 and t1 apart while keeping ONLY `spokes` locked so inner ring can flip too!
        rng = random.Random(seed_val + 100)
        t0_s = flip_steps_from_triangulation(ctx, t0, locked_edges=frozenset(spokes), num_rounds=4, rng=rng, avoid_edges=t1)
        t1_s = flip_steps_from_triangulation(ctx, t1, locked_edges=frozenset(spokes), num_rounds=4, rng=rng, avoid_edges=t0_s)
        if t0_s != t1_s and ((t0_s & t1_s) - ctx.hull_edges):
            seeds.append(make_seed_record(f"nested_shell_{n_outer}_{n_inner}_spokes{num_spokes}", pts, t0_s, t1_s))

        # Keep inner ring intact too (creates a true ring corridor split by spokes!)
        t1_ring = flip_steps_from_triangulation(
            ctx, t1, locked_edges=frozenset(spokes | inner_ring), num_rounds=5, rng=rng, avoid_edges=t0
        )
        if t0 != t1_ring and ((t0 & t1_ring) - ctx.hull_edges):
            seeds.append(make_seed_record(f"nested_ring_{n_outer}_{n_inner}_spokes{num_spokes}", pts, t0, t1_ring))

    return seeds


# ---------------------------------------------------------------------------
# Family 4: S-Curve & C-Curve Reflex Corridors with Crossing Flip Waves
# ---------------------------------------------------------------------------


def generate_reflex_corridor_seeds() -> list[dict]:
    """Curved narrow reflex corridors (C-bend and S-bend chutes) with 1-2 interior happy
    edges across the bends and shortcut vertices placed in the inner concavity."""
    seeds: list[dict] = []

    # 4a. C-curve corridor: outer convex arc + inner concave arc + 1-2 "shortcut" vertices
    # sitting inside the bay of the C, separated from the corridor by a happy bay edge!
    for segs, n_bay, seed_val in [(5, 1, 701), (6, 1, 702), (6, 2, 703), (7, 2, 704), (8, 2, 705)]:
        R_out = 1300
        R_in = 820
        raw_pts: list[Point] = []
        outer_idx: list[int] = []
        inner_idx: list[int] = []
        for i in range(segs + 1):
            ang = math.pi * (-0.15 + 1.30 * i / segs)  # 234-degree C-arc
            outer_idx.append(len(raw_pts))
            raw_pts.append((int(round(R_out * math.cos(ang))), int(round(R_out * math.sin(ang)))))
            inner_idx.append(len(raw_pts))
            raw_pts.append((int(round(R_in * math.cos(ang))), int(round(R_in * math.sin(ang)))))
        # Bay vertex(es) near center of C-curve, able to see ALL of inner_idx!
        bay_idx: list[int] = []
        for b in range(n_bay):
            bx = -180 + b * 240
            by = -250 + b * 140
            bay_idx.append(len(raw_pts))
            raw_pts.append((bx, by))

        pts = jitter_to_general_position(raw_pts, seed=seed_val)
        ctx = GeometryContext(pts)

        # Corridor walls (outer chain + inner chain + end caps)
        walls: set[Edge] = set()
        for i in range(segs):
            walls.add(canon_edge(outer_idx[i], outer_idx[i + 1]))
            walls.add(canon_edge(inner_idx[i], inner_idx[i + 1]))
        walls.add(canon_edge(outer_idx[0], inner_idx[0]))
        walls.add(canon_edge(outer_idx[segs], inner_idx[segs]))

        # Inside corridor: T0 leans forward (outer[i], inner[i+1]), T1 leans backward (inner[i], outer[i+1])!
        # Wait: alternating leaning only takes 1-2 rounds if all quads are independent!
        # To serialize makespan (>= 4 rounds!), alternate clusters or run a fan-sweep across the corridor!
        # Specifically: in T0, connect outer[0]..outer[segs] with diagonals leaning ALL one way,
        # and then push T1 via greedy longest/flipped steps inside the corridor!
        t0_corr = {canon_edge(outer_idx[i], inner_idx[i + 1]) for i in range(segs)}
        t1_corr = {canon_edge(inner_idx[i], outer_idx[i + 1]) for i in range(segs)}

        # Pick 1-2 happy interior edges on the inner wall near the apex of the C-bend
        mid = segs // 2
        happy_bay = {canon_edge(inner_idx[mid - 1], inner_idx[mid]), canon_edge(inner_idx[mid], inner_idx[mid + 1])}
        by_short = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        by_long = list(reversed(by_short))

        t0 = complete_triangulation_with_forced(ctx, walls | t0_corr, forbidden_edges=t1_corr, edge_order=by_short)
        t1 = complete_triangulation_with_forced(ctx, walls | t1_corr, forbidden_edges=t0_corr, edge_order=by_long)

        # Maximize distance inside the corridor + bay while locking ONLY `happy_bay`
        rng = random.Random(seed_val + 50)
        t0_f = flip_steps_from_triangulation(ctx, t0, locked_edges=frozenset(happy_bay), num_rounds=5, rng=rng, avoid_edges=t1)
        t1_f = flip_steps_from_triangulation(ctx, t1, locked_edges=frozenset(happy_bay), num_rounds=5, rng=rng, avoid_edges=t0_f)
        if t0_f != t1_f and ((t0_f & t1_f) - ctx.hull_edges):
            seeds.append(make_seed_record(f"ccurve_corridor_s{segs}_b{n_bay}", pts, t0_f, t1_f))

        # Also keep entire inner wall happy (trapping the corridor completely if happy edges are preserved!)
        inner_wall = frozenset(canon_edge(inner_idx[i], inner_idx[i + 1]) for i in range(segs))
        t0_w = flip_steps_from_triangulation(ctx, t0, locked_edges=inner_wall, num_rounds=6, rng=rng, avoid_edges=t1)
        t1_w = flip_steps_from_triangulation(ctx, t1, locked_edges=inner_wall, num_rounds=6, rng=rng, avoid_edges=t0_w)
        if t0_w != t1_w and ((t0_w & t1_w) - ctx.hull_edges):
            seeds.append(make_seed_record(f"ccurve_lockedwall_s{segs}_b{n_bay}", pts, t0_w, t1_w))

    return seeds


# ---------------------------------------------------------------------------
# Family 5: 4-Round Structural Bridge Gadgets (Engineered for ell* >= 4)
# ---------------------------------------------------------------------------


def generate_bridge_shortcut_seeds() -> list[dict]:
    """Directly engineered around the ell* >= 4 necessary condition:
    A central interior happy edge h = (a, b) sits inside an empty strictly convex quad
    (a, c, b, d) whose boundary edges (a, c) and (b, d) are adjacent to non-convex
    pockets with vertices seeing across h. Generates multiple high-distance pairs
    per gadget via targeted flip-graph separation with h locked."""
    seeds: list[dict] = []

    for variant, (n_top, n_bot, arch_dip, seed_val) in enumerate(
        [
            (5, 4, 240, 801),
            (6, 4, 260, 802),
            (6, 5, 220, 803),
            (7, 5, 250, 804),
            (7, 6, 200, 805),
            (8, 5, 230, 806),
        ]
    ):
        raw_pts: list[Point] = []
        # Core 4-point empty convex quad around horizontal happy edge h = (0, 1):
        # a = 0 (left), b = 1 (right), c = 2 (just above middle), d = 3 (just below middle)
        a, b, c, d = 0, 1, 2, 3
        raw_pts.append((-420, 0))    # a
        raw_pts.append((420, 11))    # b
        raw_pts.append((-23, 210))   # c (top of happy quad)
        raw_pts.append((29, -215))   # d (bottom of happy quad)

        # Upper reflex pocket above (a, c, b): curves so c is a reflex tooth blocking direct
        # chords between the left upper wing and right upper wing, while d (below h!) can see BOTH wings!
        for i in range(n_top):
            t = i / max(1, n_top - 1)  # 0..1
            x = int(round(-950 + 1900 * t))
            # W-shaped / saddle top curve: high at ends, dipping gently above c
            y = int(round(520 + 480 * ((2 * t - 1) ** 2) + (arch_dip if i % 2 == 0 else -40)))
            raw_pts.append((x, y))

        # Lower chamber below (a, d, b): reflex pocket whose vertices see past a, b into upper wings!
        for j in range(n_bot):
            t = j / max(1, n_bot - 1)
            x = int(round(-880 + 1760 * t))
            y = int(round(-(480 + 420 * ((2 * t - 1) ** 2)) - (120 if j % 2 == 1 else -30)))
            raw_pts.append((x, y))

        pts = jitter_to_general_position(raw_pts, seed=seed_val)
        ctx = GeometryContext(pts)
        h_edge = canon_edge(a, b)
        quad_bnd = {
            h_edge,
            canon_edge(a, c),
            canon_edge(c, b),
            canon_edge(b, d),
            canon_edge(d, a),
        }

        rng = random.Random(seed_val + 1000)
        by_short = sorted(ctx.all_edges, key=lambda e: edge_length_sq(pts, e))
        by_long = list(reversed(by_short))

        # Variant A: build T0 and T1 with ONLY h_edge forced happy, maximizing edge disagreement
        # (via opposite-slope ordering + multi-round flip separation avoiding t0) so we get
        # 1–3 interior happy edges and high makespan (ell* >= 4)!
        by_slope_pos = sorted(
            ctx.all_edges,
            key=lambda e: (pts[e[1]][1] - pts[e[0]][1]) * (pts[e[1]][0] - pts[e[0]][0]),
        )
        by_slope_neg = list(reversed(by_slope_pos))
        t0 = complete_triangulation_with_forced(ctx, quad_bnd, edge_order=by_slope_pos)
        t1_free_bnd = complete_triangulation_with_forced(
            ctx, {h_edge}, forbidden_edges=t0 - {h_edge}, edge_order=by_slope_neg
        )
        t1_free_bnd = flip_steps_from_triangulation(
            ctx, t1_free_bnd, locked_edges=frozenset({h_edge}), num_rounds=10, rng=rng, avoid_edges=t0
        )
        if t0 != t1_free_bnd and ((t0 & t1_free_bnd) - ctx.hull_edges):
            seeds.append(make_seed_record(f"bridge_shortcut_v{variant}_freebnd", pts, t0, t1_free_bnd))

        # Variant B: both T0 and T1 have the exact quad (a, c, b, d) ready around h,
        # while the upper and lower pockets are pushed far apart!
        t1_same_quad = complete_triangulation_with_forced(
            ctx, quad_bnd, forbidden_edges=t0 - quad_bnd, edge_order=by_slope_neg
        )
        t1_same_quad = flip_steps_from_triangulation(
            ctx, t1_same_quad, locked_edges=frozenset(quad_bnd), num_rounds=10, rng=rng, avoid_edges=t0
        )
        if t0 != t1_same_quad and ((t0 & t1_same_quad) - ctx.hull_edges):
            seeds.append(make_seed_record(f"bridge_shortcut_v{variant}_samequad", pts, t0, t1_same_quad))

        # Variant C: unlock even the quad boundary in T0 (only h_edge forced in both T0 and T1),
        # pushing T0 and T1 maximally apart around the single bottleneck happy edge h!
        t0_min_h = complete_triangulation_with_forced(ctx, {h_edge}, edge_order=by_short)
        t1_min_h = complete_triangulation_with_forced(
            ctx, {h_edge}, forbidden_edges=t0_min_h - {h_edge}, edge_order=by_long
        )
        t0_min_h = flip_steps_from_triangulation(
            ctx, t0_min_h, locked_edges=frozenset({h_edge}), num_rounds=8, rng=rng, avoid_edges=t1_min_h
        )
        t1_min_h = flip_steps_from_triangulation(
            ctx, t1_min_h, locked_edges=frozenset({h_edge}), num_rounds=8, rng=rng, avoid_edges=t0_min_h
        )
        if t0_min_h != t1_min_h and ((t0_min_h & t1_min_h) - ctx.hull_edges):
            seeds.append(make_seed_record(f"bridge_shortcut_v{variant}_singleh", pts, t0_min_h, t1_min_h))

    return seeds


# ---------------------------------------------------------------------------
# Family 6: 3-Wing Triple-Chain Pseudotriangles (verifier Theory Memo #17)
# ---------------------------------------------------------------------------


def generate_triple_chain_pseudotriangle_seeds() -> list[dict]:
    """Three inward-bowing reflex chains meeting at 3 tips (m = 4, 5, 6; n = 9..18),
    plus optional outer bypass vertices behind the reflex walls, paired via max-crossing
    triangulations sharing 1–3 interior happy edges to target ell* >= 5."""
    seeds: list[dict] = []

    configs = [
        # (m_per_chain, add_outer_apices, num_forced_happy, seed)
        (4, 0, 1, 901),
        (4, 1, 1, 902),
        (5, 0, 1, 903),
        (5, 0, 2, 904),
        (5, 1, 2, 905),
        (5, 3, 2, 906),
        (6, 0, 1, 907),
        (6, 0, 2, 908),
        (6, 3, 2, 909),
    ]

    R = 1400
    for m, n_apices, n_happy, seed_val in configs:
        rng = random.Random(seed_val)
        # 3 tip vertices on equilateral triangle
        tips: list[tuple[float, float]] = [
            (R * math.cos(math.pi / 2 + 2.0 * math.pi * k / 3.0), R * math.sin(math.pi / 2 + 2.0 * math.pi * k / 3.0))
            for k in range(3)
        ]
        raw_pts: list[Point] = [(int(round(x)), int(round(y))) for x, y in tips]

        # On each of the 3 sides connecting tip[k] -> tip[(k+1)%3], place m - 2 interior points
        # bowing INWARD toward the origin (forming 3 concave reflex chains of m vertices each!)
        chains: list[list[int]] = [[0], [1], [2]]
        for k in range(3):
            x0, y0 = tips[k]
            x1, y1 = tips[(k + 1) % 3]
            # Midpoint and inward vector (toward origin)
            mx, my = (x0 + x1) * 0.5, (y0 + y1) * 0.5
            # Bow depth: pull curve smoothly toward origin by factor bow_t = 4*t*(1-t)
            for s in range(1, m - 1):
                t = s / (m - 1)
                lx = x0 * (1.0 - t) + x1 * t
                ly = y0 * (1.0 - t) + y1 * t
                # Pull inward toward (0,0) with parabolic profile -> strictly concave from interior!
                pull = 0.42 * (4.0 * t * (1.0 - t))
                px = lx * (1.0 - pull)
                py = ly * (1.0 - pull)
                chains[k].append(len(raw_pts))
                raw_pts.append((int(round(px)), int(round(py))))
            chains[k].append((k + 1) % 3)

        # Optional outer bypass vertices sitting just outside the midpoint of reflex chain(s)
        for k in range(n_apices):
            x0, y0 = tips[k % 3]
            x1, y1 = tips[(k + 1) % 3]
            mx, my = (x0 + x1) * 0.5, (y0 + y1) * 0.5
            # Place outside the midpoint (closer to chord tip[k]-tip[k+1])
            raw_pts.append((int(round(mx * 0.96)), int(round(my * 0.96))))

        pts = jitter_to_general_position(raw_pts, seed=seed_val, max_jitter=9)
        ctx = GeometryContext(pts)

        # Candidate interior happy edges: chords from chain midpoints or inner chain segments
        cand_happy: list[Edge] = []
        for k in range(3):
            ch = chains[k]
            mid_idx = len(ch) // 2
            e_chain = canon_edge(ch[mid_idx - 1], ch[mid_idx])
            if e_chain not in ctx.hull_edges:
                cand_happy.append(e_chain)
        # Also long central diagonals connecting opposite chains
        mid0 = chains[0][len(chains[0]) // 2]
        mid1 = chains[1][len(chains[1]) // 2]
        mid2 = chains[2][len(chains[2]) // 2]
        for a, b in [(mid0, mid1), (mid1, mid2), (mid2, mid0), (0, mid1), (1, mid2)]:
            e = canon_edge(a, b)
            if e not in ctx.hull_edges and e not in cand_happy:
                cand_happy.append(e)

        # Pick `n_happy` pairwise non-crossing interior edges
        forced: set[Edge] = set()
        for e in cand_happy:
            if len(forced) >= n_happy:
                break
            if all(not segments_properly_cross(pts, e, ex) for ex in forced):
                forced.add(e)

        t0, t1 = build_max_crossing_pair(ctx, forced, rng, restarts=10)
        seeds.append(make_seed_record(f"triple_chain_m{m}_a{n_apices}_h{n_happy}", pts, t0, t1))

        # Second variant: lock ONE central cross-chain chord (e.g., tip0 to opposite chain mid)
        if len(cand_happy) >= 4:
            forced_cross = {cand_happy[3]}
            t0_c, t1_c = build_max_crossing_pair(ctx, forced_cross, rng, restarts=10)
            if t0_c != t1_c and ((t0_c & t1_c) - ctx.hull_edges):
                seeds.append(make_seed_record(f"triple_chain_cross_m{m}_a{n_apices}_h{n_happy}", pts, t0_c, t1_c))

    return seeds


# ---------------------------------------------------------------------------
# Family 7: Spiral / Concentric Twisted Rings (verifier Theory Memo #17)
# ---------------------------------------------------------------------------


def generate_spiral_concentric_seeds() -> list[dict]:
    """Twisted concentric circles (`2x6`, `2x7`, `3x4`, `3x5`, `4x3`, `4x4`, n=12..16)
    with 1–3 interior happy edges and max-crossing antipodal pairs targeting ell* >= 5..7."""
    seeds: list[dict] = []

    configs = [
        # (num_rings, pts_per_ring, twist_per_ring_frac, num_forced_happy, seed)
        (2, 6, 0.35, 1, 1001),
        (2, 6, 0.50, 2, 1002),
        (2, 7, 0.38, 1, 1003),
        (2, 7, 0.50, 2, 1004),
        (2, 8, 0.33, 2, 1005),
        (3, 4, 0.35, 1, 1006),
        (3, 4, 0.50, 2, 1007),
        (3, 5, 0.35, 1, 1008),
        (3, 5, 0.45, 2, 1009),
        (4, 3, 0.33, 1, 1010),
        (4, 3, 0.50, 2, 1011),
        (4, 4, 0.30, 2, 1012),
    ]

    for rings, k, twist_frac, n_happy, seed_val in configs:
        rng = random.Random(seed_val)
        raw_pts: list[Point] = []
        ring_indices: list[list[int]] = []
        for r in range(rings):
            # Radii from outer (1400) inward down to ~350
            rad = 1400 - int(round(r * (980.0 / max(1, rings - 1))))
            phase = 2.0 * math.pi * (r * twist_frac) / k + 0.05 * r
            idxs: list[int] = []
            for j in range(k):
                ang = 2.0 * math.pi * j / k + phase
                idxs.append(len(raw_pts))
                raw_pts.append((int(round(rad * math.cos(ang))), int(round(rad * math.sin(ang)))))
            ring_indices.append(idxs)

        pts = jitter_to_general_position(raw_pts, seed=seed_val, max_jitter=11)
        ctx = GeometryContext(pts)

        # Pick interior happy edges with high crossing degree (central spokes / inner chords!)
        interior_edges = [e for e in ctx.all_edges if e not in ctx.hull_edges]
        cross_deg = {
            e: sum(1 for o in interior_edges if o != e and segments_properly_cross(pts, e, o))
            for e in interior_edges
        }
        ranked = sorted(interior_edges, key=lambda e: (-cross_deg[e], -edge_length_sq(pts, e)))

        # Variant A: highest-crossing interior edge(s) locked happy
        forced_hi: set[Edge] = set()
        for e in ranked:
            if len(forced_hi) >= n_happy:
                break
            if all(not segments_properly_cross(pts, e, ex) for ex in forced_hi):
                forced_hi.add(e)
        t0_a, t1_a = build_max_crossing_pair(ctx, forced_hi, rng, restarts=10)
        seeds.append(make_seed_record(f"spiral_{rings}x{k}_hicross_h{n_happy}_s{seed_val}", pts, t0_a, t1_a))

        # Variant B: radial spoke(s) connecting outermost ring to innermost ring locked happy
        forced_spoke: set[Edge] = set()
        for s in range(k):
            cand = canon_edge(ring_indices[0][s], ring_indices[-1][s])
            if cand not in ctx.hull_edges and all(not segments_properly_cross(pts, cand, ex) for ex in forced_spoke):
                forced_spoke.add(cand)
                if len(forced_spoke) >= n_happy:
                    break
        if forced_spoke:
            t0_b, t1_b = build_max_crossing_pair(ctx, forced_spoke, rng, restarts=10)
            seeds.append(make_seed_record(f"spiral_{rings}x{k}_spoke_h{n_happy}_s{seed_val}", pts, t0_b, t1_b))

    return seeds


# ---------------------------------------------------------------------------
# Family 8: High-Crossing Antipodal Non-Convex Sets (verifier Theory Memo #17)
# ---------------------------------------------------------------------------


def generate_max_crossing_nonconvex_seeds() -> list[dict]:
    """Deeply non-convex point sets (n = 12..16, h <= n - 5) with 1–2 long high-crossing
    central happy diagonals and antipodal max-crossing triangulation pairs."""
    seeds: list[dict] = []
    for idx, (n_pts, n_happy, seed_val) in enumerate(
        [
            (12, 1, 1101),
            (12, 2, 1102),
            (13, 1, 1103),
            (13, 2, 1104),
            (14, 1, 1105),
            (14, 2, 1106),
            (15, 1, 1107),
            (15, 2, 1108),
            (16, 2, 1109),
        ]
    ):
        rng = random.Random(seed_val)
        # Generate a deeply non-convex point set (outer triangle/quad hull + interior cloud)
        while True:
            # 4 outer corners framing the interior cloud -> guarantees h <= 5 << n!
            raw: list[Point] = [(-1200, -1000), (1250, -950), (1180, 1080), (-1150, 1020)]
            while len(raw) < n_pts:
                raw.append((rng.randint(-820, 820), rng.randint(-750, 750)))
            ok, _ = check_general_position(raw)
            if not ok:
                continue
            ctx = GeometryContext(raw)
            if ctx.h <= n_pts - 5:
                break

        interior = [e for e in ctx.all_edges if e not in ctx.hull_edges]
        # Prefer medium-long central interior edges with high crossing degree
        cross_deg = {
            e: sum(1 for o in interior if o != e and segments_properly_cross(raw, e, o))
            for e in interior
        }
        ranked = sorted(interior, key=lambda e: (-cross_deg[e], -edge_length_sq(raw, e)))
        forced: set[Edge] = set()
        for e in ranked:
            if len(forced) >= n_happy:
                break
            if all(not segments_properly_cross(raw, e, ex) for ex in forced):
                forced.add(e)
        t0, t1 = build_max_crossing_pair(ctx, forced, rng, restarts=12)
        seeds.append(make_seed_record(f"maxcross_nc_n{n_pts}_h{n_happy}_v{idx}", raw, t0, t1))

    return seeds


# ---------------------------------------------------------------------------
# Master Generator & CLI
# ---------------------------------------------------------------------------


def generate_all_tier_a_seeds() -> list[dict]:
    seeds: list[dict] = []
    seeds.extend(generate_hhn_funnel_seeds())
    seeds.extend(generate_pinched_hourglass_seeds())
    seeds.extend(generate_double_chain_and_shell_seeds())
    seeds.extend(generate_reflex_corridor_seeds())
    seeds.extend(generate_bridge_shortcut_seeds())
    seeds.extend(generate_triple_chain_pseudotriangle_seeds())
    seeds.extend(generate_spiral_concentric_seeds())
    seeds.extend(generate_max_crossing_nonconvex_seeds())

    # Verify unique names
    names = [s["name"] for s in seeds]
    assert len(names) == len(set(names)), "Duplicate seed names generated!"
    return seeds


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate validated Tier A non-convex geometric seeds for Conjecture 3."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("artifacts/seeds_tier_a.json"),
        help="Output JSON path (default: artifacts/seeds_tier_a.json)",
    )
    parser.add_argument(
        "--probe-max-n",
        type=int,
        default=0,
        help="If > 0, run exact PySAT differential probe on all seeds with n <= probe-max-n",
    )
    parser.add_argument(
        "--probe-max-depth",
        type=int,
        default=10,
        help="Max SAT depth for --probe-max-n (default: 10)",
    )
    args = parser.parse_args(argv)

    seeds = generate_all_tier_a_seeds()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(seeds, indent=2) + "\n", encoding="utf-8")

    # Print summary statistics
    ns = [len(s["points"]) for s in seeds]
    print(
        f"Generated and validated {len(seeds)} Tier A seeds -> {args.out} "
        f"(n in [{min(ns)}, {max(ns)}], all general position, valid triangulations, >=1 interior happy edge)."
    )

    if args.probe_max_n > 0:
        ce_found: list[str] = []
        ge4_count = 0
        probed = 0
        for s in seeds:
            pts = [tuple(p) for p in s["points"]]
            if len(pts) > args.probe_max_n:
                continue
            probed += 1
            ctx = GeometryContext(pts)
            t0 = frozenset((u, v) for u, v in s["t0"])
            t1 = frozenset((u, v) for u, v in s["t_target"])
            int_happy = len((t0 & t1) - ctx.hull_edges)
            d_free, _ = exact_parallel_distance_sat(
                ctx, t0, t1, preserve_happy=False, max_depth=args.probe_max_depth
            )
            res_h = solve_sat_depth(ctx, t0, t1, d_free, preserve_happy=True)
            if d_free >= 4:
                ge4_count += 1
            status = "COUNTEREXAMPLE!!!" if not res_h.sat else "happy-ok"
            if not res_h.sat:
                ce_found.append(s["name"])
            print(
                f"  {s['name']:36s} n={ctx.n:2d} h={ctx.h:2d} int_happy={int_happy:2d} "
                f"d_free={d_free} [{status}]"
            )
        print(
            f"Probed {probed} seeds (n <= {args.probe_max_n}): "
            f"{ge4_count} with d_free >= 4, {len(ce_found)} counterexamples."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
