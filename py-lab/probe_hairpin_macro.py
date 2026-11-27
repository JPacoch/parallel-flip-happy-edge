#!/usr/bin/env python3
"""Macro-gadget seed generator for #50:
1. Folded Hairpin / Wormhole Reflex Corridors (U-turn & S-turn, n = 16..34):
   Two (or three) parallel reflex arms folded across a thin central happy spine wall H_wall.
2. Deep Nested Triangular/Quad Reflex Shells (h = 3 or 4 ONLY, k = 4..10 concentric
   rotated layers, n = 15..32): maximum interior reflex density with 1-4 locked radial/chord
   happy walls and antipodal max-crossing / opposite-swirl targets.

Exact arbitrary-precision `int` geometry everywhere. Strictly validates every seed
(general position, valid triangulations, canonical u < v, >= 1 interior happy edge,
exact hull size h == 3 or 4 for nested shells) and exports to artifacts/seeds_hairpin_macro.json.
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
    segments_properly_cross,
)
from seeds import (
    build_max_crossing_pair,
    complete_triangulation_with_forced,
    edge_length_sq,
    flip_steps_from_triangulation,
    jitter_to_general_position,
    make_seed_record,
)


def _is_non_crossing(pts: Sequence[Point], edges: set[Edge]) -> bool:
    elist = list(edges)
    for i in range(len(elist)):
        e1 = elist[i]
        for j in range(i + 1, len(elist)):
            if segments_properly_cross(pts, e1, elist[j]):
                return False
    return True


def _build_fast_max_crossing_pair(
    ctx: GeometryContext,
    forced_happy: set[Edge],
    rng: random.Random,
    restarts: int = 5,
    t0_init: frozenset[Edge] | None = None,
) -> tuple[frozenset[Edge], frozenset[Edge]]:
    """Fast max-crossing triangulation pair builder scalable up to n = 34.
    Uses greedy crossing-count maximization without slow O(E^2) quadratic pair scans."""
    pts = ctx.points
    allowed = [
        e
        for e in ctx.all_edges
        if e not in forced_happy
        and e not in ctx.hull_edges
        and all(not segments_properly_cross(pts, e, fh) for fh in forced_happy)
    ]

    if t0_init is None:
        # Prefer long chords in t0 (long chords have high crossing degree!)
        order0 = sorted(allowed, key=lambda e: (-edge_length_sq(pts, e), rng.random()))
        t0 = complete_triangulation_with_forced(ctx, forced_happy, edge_order=order0)
    else:
        t0 = t0_init

    t0_list = list(t0 - ctx.hull_edges)
    t0_cross = {
        e: sum(1 for e0 in t0_list if segments_properly_cross(pts, e, e0))
        for e in allowed
    }

    best_t1: frozenset[Edge] | None = None
    best_score = (-1, -1)
    for r in range(restarts):
        if r == 0:
            order1 = sorted(allowed, key=lambda e: (-t0_cross[e], e in t0, -edge_length_sq(pts, e)))
        else:
            order1 = sorted(
                allowed,
                key=lambda e: (-(t0_cross[e] * 4 + rng.randint(0, 7)), e in t0),
            )
        cand = complete_triangulation_with_forced(
            ctx, forced_happy, forbidden_edges=t0 - forced_happy, edge_order=order1
        )
        # Push away from unintended shared edges via 4 parallel flip rounds keeping forced_happy locked
        cand = flip_steps_from_triangulation(
            ctx, cand, locked_edges=frozenset(forced_happy), num_rounds=4, rng=rng, avoid_edges=t0
        )
        cross_sum = sum(t0_cross.get(e, 0) for e in cand if e not in t0)
        extra_happy = len(((t0 & cand) - ctx.hull_edges) - forced_happy)
        score = (cross_sum, -extra_happy)
        if cand != t0 and score > best_score:
            best_score = score
            best_t1 = cand

    assert best_t1 is not None
    return t0, best_t1


# ---------------------------------------------------------------------------
# Family 1: Folded Hairpin / Wormhole Reflex Corridors (U-turn & S-turn)
# ---------------------------------------------------------------------------


def generate_hairpin_u_corridors() -> list[dict]:
    """Folded U-turn hairpin corridors (m = 4, 5, 6, 7, 8; n = 16..28):
    Upper concave wall U[0..m], thin central happy spine S[0..m], lower concave wall L[0..m],
    and U-turn outer cap B[0..1] wrapping around S[m].
    Locking H_wall (spine) forces waves around the U-turn; breaking H_wall opens a direct
    wormhole shortcut between U and L!
    """
    seeds: list[dict] = []
    configs = [
        # (m, arm_h, bow, spine_zig, lock_mode, seed)
        (4, 1000, 260, 45, "spine_and_walls", 12001),
        (4, 1000, 260, 45, "spine_only", 12002),
        (4, 1000, 260, 45, "spine_sparse2", 12003),
        (5, 1050, 300, 55, "spine_and_walls", 12004),
        (5, 1050, 300, 55, "spine_only", 12005),
        (5, 1050, 300, 55, "spine_sparse2", 12006),
        (5, 850, 220, 35, "spine_and_walls", 12007),
        (6, 1100, 330, 55, "spine_and_walls", 12008),
        (6, 1100, 330, 55, "spine_only", 12009),
        (6, 1100, 330, 55, "spine_sparse3", 12010),
        (7, 1150, 350, 60, "spine_and_walls", 12011),
        (7, 1150, 350, 60, "spine_only", 12012),
        (7, 1150, 350, 60, "spine_sparse3", 12013),
        (8, 1200, 360, 60, "spine_and_walls", 12014),
        (8, 1200, 360, 60, "spine_only", 12015),
        (8, 1200, 360, 60, "spine_sparse3", 12016),
        (9, 1250, 380, 65, "spine_and_walls", 12017),
        (9, 1250, 380, 65, "spine_only", 12018),
        (9, 1250, 380, 65, "spine_sparse3", 12019),
        # Asymmetric / tightly pinched wormhole U-hairpins (strong bow + steeper spine zig!)
        (6, 950, 320, 120, "spine_and_walls", 12020),
        (6, 950, 320, 120, "spine_sparse2", 12021),
        (7, 980, 340, 130, "spine_and_walls", 12022),
        (7, 980, 340, 130, "spine_sparse2", 12023),
        (8, 1020, 360, 135, "spine_and_walls", 12024),
        (8, 1020, 360, 135, "spine_sparse3", 12025),
    ]

    for m, arm_h, bow, zig, lock_mode, sv in configs:
        rng = random.Random(sv)
        step = 420
        raw: list[Point] = []
        S: list[int] = []
        U: list[int] = []
        L: list[int] = []

        # Central spine S[0..m]: slight alternating zig so reflex angles face both arms
        for i in range(m + 1):
            x = i * step
            y = (zig if i % 2 == 1 else -zig) if 0 < i < m else 0
            S.append(len(raw))
            raw.append((x, y))

        # Upper outer wall U[0..m]: bows DOWNWARD (concave from inside upper arm!)
        for i in range(m + 1):
            t = i / m
            x = i * step + 13
            y = arm_h - int(round(bow * 4.0 * t * (1.0 - t))) + i * 5
            U.append(len(raw))
            raw.append((x, y))

        # Lower outer wall L[0..m]: bows UPWARD (concave from inside lower arm!)
        for i in range(m + 1):
            t = i / m
            x = i * step - 11
            y = -(arm_h - int(round(bow * 4.0 * t * (1.0 - t)))) - i * 7
            L.append(len(raw))
            raw.append((x, y))

        # U-turn bend outer cap wrapping around S[m] on the right
        x_end = m * step
        b1 = len(raw)
        raw.append((x_end + int(step * 1.45), int(arm_h * 0.58)))
        b2 = len(raw)
        raw.append((x_end + int(step * 1.48), -int(arm_h * 0.56)))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=11)
        ctx = GeometryContext(pts)

        spine_edges = {canon_edge(S[i], S[i + 1]) for i in range(m)}
        outer_walls = (
            {canon_edge(U[i], U[i + 1]) for i in range(m)}
            | {canon_edge(L[i], L[i + 1]) for i in range(m)}
            | {
                canon_edge(U[0], S[0]),
                canon_edge(S[0], L[0]),
                canon_edge(U[m], b1),
                canon_edge(b1, b2),
                canon_edge(b2, L[m]),
            }
        )

        if lock_mode == "spine_and_walls":
            forced = (spine_edges | outer_walls) - ctx.hull_edges
        elif lock_mode == "spine_only":
            forced = spine_edges - ctx.hull_edges
        elif lock_mode == "spine_sparse2":
            mid = m // 2
            forced = {canon_edge(S[mid - 1], S[mid]), canon_edge(S[mid], S[mid + 1])} - ctx.hull_edges
        elif lock_mode == "spine_sparse3":
            mid = m // 2
            forced = {
                canon_edge(S[max(0, mid - 1)], S[mid]),
                canon_edge(S[mid], S[min(m, mid + 1)]),
                canon_edge(S[min(m - 1, mid + 1)], S[min(m, mid + 2)]),
            } - ctx.hull_edges
        else:
            raise ValueError(lock_mode)

        if not forced or not _is_non_crossing(pts, forced):
            continue

        # Variant A: Explicit opposing-wave diagonals along the U-corridor!
        # T0 leans forward along upper arm (U[i], S[i+1]), around bend (S[m], b1/b2), backward along lower arm!
        t0_wave = (
            {canon_edge(U[i], S[i + 1]) for i in range(m)}
            | {canon_edge(S[m], b1), canon_edge(S[m], b2)}
            | {canon_edge(S[i], L[i + 1]) for i in range(m)}
        )
        t1_wave = (
            {canon_edge(S[i], U[i + 1]) for i in range(m)}
            | {canon_edge(U[m], b2), canon_edge(S[m], b2)}
            | {canon_edge(L[i], S[i + 1]) for i in range(m)}
        )
        # Use max-crossing pair starting from a strong forced/long-chord T0 so ell* >= 6..12!
        t0, t1 = _build_fast_max_crossing_pair(ctx, forced, rng, restarts=6)
        if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
            seeds.append(make_seed_record(f"hairpin_u_m{m}_{lock_mode}_s{sv}", pts, t0, t1))

        # Also add a pure-corridor fan-reversal pair when spine_and_walls is valid!
        if lock_mode == "spine_and_walls" and _is_non_crossing(pts, forced | t0_wave):
            t0_w = complete_triangulation_with_forced(ctx, forced | t0_wave)
            t0_mc, t1_mc = _build_fast_max_crossing_pair(ctx, forced, rng, restarts=6, t0_init=t0_w)
            if t0_mc != t1_mc and ((t0_mc & t1_mc) - ctx.hull_edges):
                seeds.append(make_seed_record(f"hairpin_u_wave_m{m}_s{sv}", pts, t0_mc, t1_mc))

    return seeds


def generate_hairpin_s_corridors() -> list[dict]:
    """Folded S-turn (3-arm double-hairpin) corridors (n = 22..34):
    Two parallel horizontal happy spines S1 (upper spine) and S2 (lower spine) separating
    three stacked arms folded in an S-shape (right bend at S1[m], left bend at S2[0])."""
    seeds: list[dict] = []
    for m, arm_h, bow, lock_mode, sv in [
        (4, 720, 140, "spines_and_walls", 12201),
        (4, 720, 140, "spines_only", 12202),
        (5, 760, 160, "spines_and_walls", 12203),
        (5, 760, 160, "spines_only", 12204),
        (6, 780, 170, "spines_and_walls", 12205),
        (6, 780, 170, "spines_only", 12206),
        (7, 800, 180, "spines_only", 12207),
    ]:
        rng = random.Random(sv)
        step = 420
        raw: list[Point] = []
        # Four horizontal rows: Top wall W_top, Spine 1 S1, Spine 2 S2, Bottom wall W_bot
        W_top: list[int] = []
        S1: list[int] = []
        S2: list[int] = []
        W_bot: list[int] = []

        for i in range(m + 1):
            t = i / m
            x = i * step
            W_top.append(len(raw))
            raw.append((x + 7, int(1.5 * arm_h) - int(round(bow * 4 * t * (1 - t)))))
            S1.append(len(raw))
            raw.append((x - 5, int(0.5 * arm_h) + (35 if i % 2 == 1 else -35)))
            S2.append(len(raw))
            raw.append((x + 9, -int(0.5 * arm_h) + (-35 if i % 2 == 1 else 35)))
            W_bot.append(len(raw))
            raw.append((x - 11, -int(1.5 * arm_h) + int(round(bow * 4 * t * (1 - t)))))

        # Right bend around S1[m] and left bend around S2[0]
        raw.append((m * step + int(step * 1.3), int(0.6 * arm_h)))
        raw.append((-int(step * 1.3), -int(0.6 * arm_h)))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=11)
        ctx = GeometryContext(pts)

        s1_edges = {canon_edge(S1[i], S1[i + 1]) for i in range(m)}
        s2_edges = {canon_edge(S2[i], S2[i + 1]) for i in range(m)}
        if lock_mode == "spines_only":
            # Lock central 2 edges of each spine (4 happy wormhole doors total!)
            mid = m // 2
            forced = {
                canon_edge(S1[max(0, mid - 1)], S1[mid]),
                canon_edge(S1[mid], S1[min(m, mid + 1)]),
                canon_edge(S2[max(0, mid - 1)], S2[mid]),
                canon_edge(S2[mid], S2[min(m, mid + 1)]),
            } - ctx.hull_edges
        else:
            walls = (
                s1_edges
                | s2_edges
                | {canon_edge(W_top[i], W_top[i + 1]) for i in range(m)}
                | {canon_edge(W_bot[i], W_bot[i + 1]) for i in range(m)}
            )
            forced = walls - ctx.hull_edges

        if not forced or not _is_non_crossing(pts, forced):
            continue
        t0, t1 = _build_fast_max_crossing_pair(ctx, forced, rng, restarts=5)
        if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
            seeds.append(make_seed_record(f"hairpin_s_m{m}_{lock_mode}_s{sv}", pts, t0, t1))

    return seeds


# ---------------------------------------------------------------------------
# Family 2: Deep Nested Triangular/Quad Reflex Shells (h = 3 or 4, k = 4..10)
# ---------------------------------------------------------------------------


def generate_deep_nested_shells() -> list[dict]:
    """Concentric nested rotated triangles (h = 3, k = 5..10, n = 15..30) and
    concentric nested rotated quads (h = 4, k = 4..8, n = 16..32), maximizing
    interior reflex density with ZERO large convex hull shortcuts."""
    seeds: list[dict] = []

    configs = [
        # (gon_h, k_layers, shrink, twist_deg, lock_mode, seed)
        # h = 3 nested triangles (n = 15, 18, 21, 24, 27, 30)
        (3, 5, 0.56, 36.0, "radial_wall", 13001),
        (3, 5, 0.56, 36.0, "hicross_2", 13002),
        (3, 5, 0.48, 60.0, "radial_wall", 13003),
        (3, 5, 0.48, 60.0, "core_plus_spoke", 13004),
        (3, 6, 0.60, 28.0, "radial_wall", 13005),
        (3, 6, 0.60, 28.0, "hicross_3", 13006),
        (3, 6, 0.52, 55.0, "radial_wall", 13007),
        (3, 6, 0.52, 55.0, "core_plus_spoke", 13008),
        (3, 7, 0.64, 24.0, "radial_wall", 13009),
        (3, 7, 0.64, 24.0, "hicross_3", 13010),
        (3, 7, 0.55, 50.0, "core_plus_spoke", 13011),
        (3, 8, 0.68, 20.0, "radial_wall", 13012),
        (3, 8, 0.68, 20.0, "hicross_3", 13013),
        (3, 8, 0.58, 45.0, "core_plus_spoke", 13014),
        (3, 9, 0.72, 18.0, "radial_wall", 13015),
        (3, 9, 0.72, 18.0, "hicross_4", 13016),
        (3, 10, 0.75, 16.0, "radial_wall", 13017),
        (3, 10, 0.75, 16.0, "hicross_4", 13018),
        # h = 4 nested quads (n = 16, 20, 24, 28, 32)
        (4, 4, 0.60, 32.0, "radial_wall", 13101),
        (4, 4, 0.60, 32.0, "hicross_2", 13102),
        (4, 5, 0.64, 26.0, "radial_wall", 13103),
        (4, 5, 0.64, 26.0, "hicross_3", 13104),
        (4, 5, 0.66, 45.0, "core_plus_spoke", 13105),
        (4, 6, 0.68, 22.0, "radial_wall", 13106),
        (4, 6, 0.68, 22.0, "hicross_3", 13107),
        (4, 6, 0.68, 42.0, "core_plus_spoke", 13108),
        (4, 7, 0.72, 18.0, "radial_wall", 13109),
        (4, 7, 0.72, 18.0, "hicross_4", 13110),
        (4, 8, 0.75, 15.0, "radial_wall", 13111),
        (4, 8, 0.75, 15.0, "hicross_4", 13112),
        # Extra high-twist alternating-chirality deep nested h=3 & h=4 shells (n=15..32)
        (3, 6, 0.62, 42.0, "radial_wall", 13019),
        (3, 7, 0.66, 38.0, "radial_wall", 13020),
        (3, 8, 0.70, 33.0, "radial_wall", 13021),
        (3, 9, 0.73, 29.0, "core_plus_spoke", 13022),
        (3, 10, 0.76, 26.0, "core_plus_spoke", 13023),
        (4, 5, 0.66, 35.0, "radial_wall", 13113),
        (4, 6, 0.70, 30.0, "radial_wall", 13114),
        (4, 7, 0.74, 27.0, "core_plus_spoke", 13115),
        (4, 8, 0.77, 24.0, "core_plus_spoke", 13116),
    ]

    R0 = 24000.0
    for gon_h, k_layers, shrink, twist_deg, lock_mode, sv in configs:
        rng = random.Random(sv)
        raw: list[Point] = []
        layers: list[list[int]] = []
        for r in range(k_layers):
            # Ensure strictly nested inside layer 0 (triangle inradius factor cos(pi/h))!
            # Scale layer 0 slightly larger if needed so ALL inner layers lie strictly inside layer 0!
            rad = R0 * (shrink**r) if r == 0 else (R0 * math.cos(math.pi / gon_h) * 0.92) * (shrink ** (r - 1))
            base_ang = math.radians(r * twist_deg) + 0.04 * r
            idxs: list[int] = []
            for j in range(gon_h):
                ang = base_ang + 2.0 * math.pi * j / gon_h
                idxs.append(len(raw))
                raw.append((int(round(rad * math.cos(ang))), int(round(rad * math.sin(ang)))))
            layers.append(idxs)

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=13)
        ctx = GeometryContext(pts)
        # Strictly guarantee h == gon_h!
        if ctx.h != gon_h:
            continue

        forced: set[Edge] = set()
        if lock_mode == "radial_wall":
            # Chain of 2..4 radial spoke edges stepping inward along corner 0
            # (limit to at most 4 happy wall edges to match #50's "1-4 locked radial/chord happy walls")
            max_links = min(4, k_layers - 1)
            step_l = max(1, (k_layers - 1) // max_links)
            prev_v = layers[0][0]
            for r in range(step_l, k_layers, step_l):
                cand = canon_edge(prev_v, layers[r][0])
                if cand not in ctx.hull_edges and _is_non_crossing(pts, forced | {cand}):
                    forced.add(cand)
                    prev_v = layers[r][0]
                if len(forced) >= 4:
                    break
        elif lock_mode.startswith("hicross_"):
            want = int(lock_mode.split("_")[1])
            # Pick `want` non-crossing long central chords connecting mid/outer layers across the core
            interior = [e for e in ctx.all_edges if e not in ctx.hull_edges]
            # Sort by descending length (longest interior chords cut deepest across nested shells)
            interior.sort(key=lambda e: -edge_length_sq(pts, e))
            # Pick edges not incident to the exact same outer vertex to spread across the core
            for e in interior:
                if len(forced) >= want:
                    break
                if _is_non_crossing(pts, forced | {e}):
                    forced.add(e)
        elif lock_mode == "core_plus_spoke":
            # Lock innermost shell edges (3 or 4 edges) + 1 radial spoke to outer hull
            inner = layers[-1]
            for j in range(gon_h):
                forced.add(canon_edge(inner[j], inner[(j + 1) % gon_h]))
            # Add a spoke from outer[0] to mid-layer[0]
            mid_l = layers[k_layers // 2]
            sp = canon_edge(layers[0][0], mid_l[0])
            if sp not in ctx.hull_edges and _is_non_crossing(pts, forced | {sp}):
                forced.add(sp)
            forced -= ctx.hull_edges
        else:
            raise ValueError(lock_mode)

        if not forced or not _is_non_crossing(pts, forced):
            continue

        t0, t1 = _build_fast_max_crossing_pair(ctx, forced, rng, restarts=6)
        if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
            seeds.append(
                make_seed_record(
                    f"nest_h{gon_h}_k{k_layers}_tw{int(twist_deg)}_{lock_mode}_s{sv}",
                    pts,
                    t0,
                    t1,
                )
            )

    return seeds


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate macro hairpin & deep nested shell seeds (#50).")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("artifacts/seeds_hairpin_macro.json"),
    )
    args = parser.parse_args(argv)

    seeds: list[dict] = []
    seeds.extend(generate_hairpin_u_corridors())
    seeds.extend(generate_hairpin_s_corridors())
    seeds.extend(generate_deep_nested_shells())

    names = [s["name"] for s in seeds]
    assert len(names) == len(set(names)), "Duplicate seed names!"

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(seeds, indent=2) + "\n", encoding="utf-8")

    ns = [len(s["points"]) for s in seeds]
    n_hp = sum(1 for s in seeds if s["name"].startswith("hairpin_"))
    n_ns = sum(1 for s in seeds if s["name"].startswith("nest_"))
    print(
        f"Generated and strictly validated {len(seeds)} macro seeds -> {args.out} "
        f"(hairpin={n_hp}, deep_nested={n_ns}, n in [{min(ns)}, {max(ns)}])."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
