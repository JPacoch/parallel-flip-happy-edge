#!/usr/bin/env python3
"""Single-threaded exact-integer probe of the Dehn-Twist Cut-Annulus topological gadget (#33):
1. 3-ring concentric cut-annulus (inner A, middle C twisted by alpha, outer B twisted by beta;
   k = 4, 5, 6, 7, n = 12..21) with solid happy hole A and 3 radial cut modes:
   (i) direct spoke (a_0, b_0), (ii) 2-edge cut (a_0, c_0)+(c_0, b_0), (iii) single spoke (a_0, c_0) or (c_0, b_0).
2. Elongated thin inner obstacle A (3..4 pts) inside 1-2 outer rings with radial cut.
3. 2-ring cut-annulus (k = 6..10) with single radial happy spoke (a_0, b_0) sweeping
   R_outer / R_inner in {1.3, 1.8, 2.5, 4.0, 8.0, 20.0}.

T_0 = maximally CW-spiraling triangulation of the cut annulus (avoiding cut crossings),
T_1 = maximally CCW-spiraling triangulation of the cut annulus.

Evaluates d_p^free, d_p^happy, crit_nontriv, and |Core| (single-threaded PySAT Cadical195).
Freezes any counterexample immediately to artifacts/witness_raw_<ts>_annulus.json.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from pathlib import Path
from typing import Sequence

from verify_independent import (
    Edge,
    GeometryContext,
    Point,
    canon_edge,
    exact_parallel_distance_sat,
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
from attack_3wing import analyze_crit_and_core


def build_swirl_triangulations(
    ctx: GeometryContext,
    forced_happy: set[Edge],
    inner_set: set[int],
    outer_set: set[int],
    middle_set: set[int] = frozenset(),  # type: ignore[assignment]
) -> tuple[frozenset[Edge], frozenset[Edge]]:
    """Construct maximally CW-spiraling T_0 and maximally CCW-spiraling T_1 sharing
    `forced_happy`, using exact integer signed swirl (cross product & radial span)."""
    pts = ctx.points

    # Classify vertex ring layer: 0=inner, 1=middle, 2=outer
    def layer(v: int) -> int:
        if v in inner_set:
            return 0
        if v in middle_set:
            return 1
        return 2

    def swirl_score(e: Edge, direction: int) -> tuple[int, int, int]:
        """direction = +1 for CCW spiral (outer vertex CCW ahead of inner vertex),
        direction = -1 for CW spiral (outer vertex CW ahead of inner vertex)."""
        u, v = e
        lu, lv = layer(u), layer(v)
        # Orient edge from lower ring to higher ring if cross-ring
        if lu < lv:
            lo, hi = u, v
        elif lv < lu:
            lo, hi = v, u
        else:
            # Same-ring chord: secondary priority (only after cross-ring spirals)
            return (1, 0, edge_length_sq(pts, e))

        # Signed area p_lo x p_hi: >0 means hi is CCW ahead of lo, <0 means hi is CW ahead of lo!
        cross = pts[lo][0] * pts[hi][1] - pts[lo][1] * pts[hi][0]
        # Signed swirl along desired direction (higher = stronger spiral in chosen direction!)
        aligned = direction * cross
        # Prioritize cross-ring edges strongly aligned with `direction` (largest angular twist first!)
        # Normalize roughly by multiplying aligned sign & length^2 or raw cross (which grows with sin(dtheta)*r_lo*r_hi)
        return (0, -aligned, -edge_length_sq(pts, e))

    allowed = [
        e
        for e in ctx.all_edges
        if e not in forced_happy
        and e not in ctx.hull_edges
        and all(not segments_properly_cross(pts, e, fh) for fh in forced_happy)
    ]

    order_cw = sorted(allowed, key=lambda e: swirl_score(e, -1))
    order_ccw = sorted(allowed, key=lambda e: swirl_score(e, +1))

    t0 = complete_triangulation_with_forced(ctx, forced_happy, edge_order=order_cw)
    t1 = complete_triangulation_with_forced(
        ctx, forced_happy, forbidden_edges=t0 - forced_happy, edge_order=order_ccw
    )
    return t0, t1


def make_hole_triangulation_edges(pts: Sequence[Point], ring_verts: Sequence[int]) -> set[Edge]:
    """Ring boundary edges + fixed fan triangulation inside convex hole `ring_verts`."""
    k = len(ring_verts)
    edges = {canon_edge(ring_verts[i], ring_verts[(i + 1) % k]) for i in range(k)}
    for i in range(2, k - 1):
        edges.add(canon_edge(ring_verts[0], ring_verts[i]))
    return edges


def generate_three_ring_annuli() -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    # (k, r1, r2, r3, alpha_frac, beta_frac, cut_mode, seed)
    configs = [
        (4, 320, 780, 1500, 0.35, 0.15, "direct_ab", 9001),
        (4, 320, 780, 1500, 0.02, 0.04, "two_edge_acb", 9002),
        (4, 320, 780, 1500, 0.25, 0.50, "single_ac", 9003),
        (4, 320, 780, 1500, 0.25, 0.50, "single_cb", 9004),
        (5, 300, 760, 1550, 0.42, 0.08, "direct_ab", 9005),
        (5, 300, 760, 1550, 0.03, 0.05, "two_edge_acb", 9006),
        (5, 300, 760, 1550, 0.30, 0.60, "single_ac", 9007),
        (5, 300, 760, 1550, 0.30, 0.60, "single_cb", 9008),
        (5, 420, 760, 1200, 0.45, 0.06, "direct_ab", 9009),
        (5, 420, 760, 1200, 0.02, 0.04, "two_edge_acb", 9010),
        (6, 300, 780, 1600, 0.45, 0.06, "direct_ab", 9011),
        (6, 300, 780, 1600, 0.02, 0.05, "two_edge_acb", 9012),
        (6, 300, 780, 1600, 0.33, 0.66, "single_ac", 9013),
        (6, 300, 780, 1600, 0.33, 0.66, "single_cb", 9014),
        (6, 520, 900, 1400, 0.48, 0.05, "direct_ab", 9015),
        (6, 520, 900, 1400, 0.02, 0.03, "two_edge_acb", 9016),
        (7, 340, 820, 1650, 0.46, 0.05, "direct_ab", 9017),
        (7, 340, 820, 1650, 0.02, 0.04, "two_edge_acb", 9018),
        (7, 340, 820, 1650, 0.35, 0.70, "single_ac", 9019),
    ]

    for k, r1, r2, r3, a_frac, b_frac, cut_mode, sv in configs:
        raw: list[Point] = []
        A = list(range(0, k))
        C = list(range(k, 2 * k))
        B = list(range(2 * k, 3 * k))
        for i in range(k):
            ang = 2.0 * math.pi * i / k
            raw.append((int(round(r1 * math.cos(ang))), int(round(r1 * math.sin(ang)))))
        for i in range(k):
            ang = 2.0 * math.pi * (i + a_frac) / k
            raw.append((int(round(r2 * math.cos(ang))), int(round(r2 * math.sin(ang)))))
        for i in range(k):
            ang = 2.0 * math.pi * (i + b_frac) / k
            raw.append((int(round(r3 * math.cos(ang))), int(round(r3 * math.sin(ang)))))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=9)
        ctx = GeometryContext(pts)

        hole_edges = make_hole_triangulation_edges(pts, A)
        if cut_mode == "direct_ab":
            cut_edges = {canon_edge(A[0], B[0])}
        elif cut_mode == "two_edge_acb":
            cut_edges = {canon_edge(A[0], C[0]), canon_edge(C[0], B[0])}
        elif cut_mode == "single_ac":
            cut_edges = {canon_edge(A[0], C[0])}
        elif cut_mode == "single_cb":
            cut_edges = {canon_edge(C[0], B[0])}
        else:
            raise ValueError(cut_mode)

        forced = set(ctx.hull_edges) | hole_edges | cut_edges
        # Verify forced edges are non-crossing
        flist = list(forced)
        if any(
            segments_properly_cross(pts, flist[i], flist[j])
            for i in range(len(flist))
            for j in range(i + 1, len(flist))
        ):
            continue

        t0, t1 = build_swirl_triangulations(ctx, forced, set(A), set(B), set(C))
        if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
            name = f"ann3_k{k}_r{r1}_{r2}_{r3}_{cut_mode}"
            out.append((name, pts, t0, t1))

        # High-crossing antipodal pair on the exact same cut-annulus (pushes ell* >= 6..9!)
        rng_mc = random.Random(sv + 500)
        t0_mc, t1_mc = build_max_crossing_pair(ctx, forced, rng_mc, t0_init=t0, restarts=6)
        if t0_mc != t1_mc and ((t0_mc & t1_mc) - ctx.hull_edges):
            out.append((f"ann3_mc_k{k}_r{r1}_{r2}_{r3}_{cut_mode}", pts, t0_mc, t1_mc))

        # Also test a variant WITHOUT locking hole_edges (only cut_edges!)
        forced_cut_only = set(ctx.hull_edges) | cut_edges
        t0_c, t1_c = build_swirl_triangulations(ctx, forced_cut_only, set(A), set(B), set(C))
        if t0_c != t1_c and ((t0_c & t1_c) - ctx.hull_edges):
            name_c = f"ann3_cutonly_k{k}_r{r1}_{r2}_{r3}_{cut_mode}"
            out.append((name_c, pts, t0_c, t1_c))

        t0_cmc, t1_cmc = build_max_crossing_pair(ctx, forced_cut_only, rng_mc, t0_init=t0_c, restarts=6)
        if t0_cmc != t1_cmc and ((t0_cmc & t1_cmc) - ctx.hull_edges):
            out.append((f"ann3_cutonly_mc_k{k}_r{r1}_{r2}_{r3}_{cut_mode}", pts, t0_cmc, t1_cmc))

    return out


def generate_star_walled_periodic_double_chain() -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """Ring-shaped periodic double-chain: convex inner hole A (k pts), star-indented outer
    wall B (k tips + k inward reflex notches, OR k pts with alternating radii blocking outer
    chords (b_i, b_{i+2})), with ONE radial happy cut (a_0, b_0). Forces max-crossing
    annulus unwinding when cut is locked vs synchronous periodic rotation when broken."""
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    for k, r_in, r_notch, r_tip, sv in [
        (5, 420, 860, 1450, 9701),
        (6, 440, 880, 1500, 9702),
        (6, 320, 740, 1550, 9703),
        (7, 460, 900, 1550, 9704),
        (5, 360, 720, 1500, 9705),
    ]:
        raw: list[Point] = []
        A = list(range(k))
        for i in range(k):
            ang = 2.0 * math.pi * i / k
            raw.append((int(round(r_in * math.cos(ang))), int(round(r_in * math.sin(ang)))))
        # Alternating star outer wall: tip_i at angle i, notch_i at angle i + 0.5
        B_tips: list[int] = []
        B_notches: list[int] = []
        B_all: list[int] = []
        for i in range(k):
            ang_t = 2.0 * math.pi * i / k + 0.03
            B_tips.append(len(raw))
            B_all.append(len(raw))
            raw.append((int(round(r_tip * math.cos(ang_t))), int(round(r_tip * math.sin(ang_t)))))
            ang_n = 2.0 * math.pi * (i + 0.5) / k + 0.02
            B_notches.append(len(raw))
            B_all.append(len(raw))
            raw.append((int(round(r_notch * math.cos(ang_n))), int(round(r_notch * math.sin(ang_n)))))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=9)
        ctx = GeometryContext(pts)
        hole_edges = make_hole_triangulation_edges(pts, A)
        star_wall = {canon_edge(B_all[i], B_all[(i + 1) % (2 * k)]) for i in range(2 * k)}
        cut = {canon_edge(A[0], B_tips[0])}

        # Variant 1: solid hole A + star wall B + radial cut locked
        forced1 = set(ctx.hull_edges) | hole_edges | star_wall | cut
        fl = list(forced1)
        if not any(segments_properly_cross(pts, fl[i], fl[j]) for i in range(len(fl)) for j in range(i + 1, len(fl))):
            rng = random.Random(sv)
            t0, t1 = build_max_crossing_pair(ctx, forced1, rng, restarts=8)
            if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
                out.append((f"star_ann_sealed_k{k}_s{sv}", pts, t0, t1))

        # Variant 2: ONLY hole A + radial cut locked (outer star notches unlocked!)
        forced2 = set(ctx.hull_edges) | hole_edges | cut
        fl2 = list(forced2)
        if not any(segments_properly_cross(pts, fl2[i], fl2[j]) for i in range(len(fl2)) for j in range(i + 1, len(fl2))):
            rng = random.Random(sv + 50)
            t0, t1 = build_max_crossing_pair(ctx, forced2, rng, restarts=8)
            if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
                out.append((f"star_ann_open_k{k}_s{sv}", pts, t0, t1))
    return out


def generate_thin_obstacle_annuli() -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """Thin elongated inner triangle/quad obstacle A (3..4 pts) inside 1-2 outer rings."""
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    configs = [
        # (n_hole, n_mid, n_out, aspect_x, aspect_y, seed)
        (3, 0, 9, 520, 75, 9201),
        (3, 0, 11, 560, 70, 9202),
        (4, 0, 10, 580, 65, 9203),
        (4, 0, 12, 600, 60, 9204),
        (3, 6, 6, 480, 70, 9205),
        (3, 7, 7, 500, 65, 9206),
        (4, 6, 6, 520, 60, 9207),
        (4, 7, 7, 540, 55, 9208),
    ]
    for nh, nm, no, ax, ay, sv in configs:
        raw: list[Point] = []
        if nh == 3:
            raw.extend([(-ax, -ay // 2), (ax, 0), (-ax // 4, ay)])
        else:
            raw.extend([(-ax, -ay // 2), (ax, -ay // 3), (ax // 3, ay), (-ax // 2, ay)])
        A = list(range(nh))
        C: list[int] = []
        if nm > 0:
            for i in range(nm):
                ang = 2.0 * math.pi * (i + 0.18) / nm
                C.append(len(raw))
                raw.append((int(round(920 * math.cos(ang))), int(round(920 * math.sin(ang)))))
        B: list[int] = []
        for i in range(no):
            ang = 2.0 * math.pi * (i + 0.04) / no
            B.append(len(raw))
            raw.append((int(round(1600 * math.cos(ang))), int(round(1600 * math.sin(ang)))))

        pts = jitter_to_general_position(raw, seed=sv, max_jitter=9)
        ctx = GeometryContext(pts)
        hole_edges = make_hole_triangulation_edges(pts, A)
        # Radial cut from right tip A[1] to outer vertex B[0] (or via C[0])
        cut = {canon_edge(A[1], B[0])}
        forced = set(ctx.hull_edges) | hole_edges | cut
        flist = list(forced)
        if any(
            segments_properly_cross(pts, flist[i], flist[j])
            for i in range(len(flist))
            for j in range(i + 1, len(flist))
        ):
            if C:
                cut = {canon_edge(A[1], C[0]), canon_edge(C[0], B[0])}
                forced = set(ctx.hull_edges) | hole_edges | cut
                flist = list(forced)
                if any(
                    segments_properly_cross(pts, flist[i], flist[j])
                    for i in range(len(flist))
                    for j in range(i + 1, len(flist))
                ):
                    continue
            else:
                continue

        t0, t1 = build_swirl_triangulations(ctx, forced, set(A), set(B), set(C))
        if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
            out.append((f"thinobs_h{nh}_m{nm}_o{no}", pts, t0, t1))

    return out


def generate_two_ring_ratio_sweep() -> list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]]:
    """2-ring cut-annulus (A + B, k = 6..10) with single radial happy spoke (a_0, b_0)
    sweeping R_outer / R_inner in {1.3, 1.8, 2.5, 4.0, 8.0, 20.0}."""
    out: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    r_in = 300
    ratios = [1.3, 1.8, 2.5, 4.0, 8.0, 20.0]
    sv = 9500
    for k in (6, 7, 8, 9, 10):
        for ratio in ratios:
            sv += 1
            r_out = int(round(r_in * ratio))
            raw: list[Point] = []
            A = list(range(k))
            B = list(range(k, 2 * k))
            for i in range(k):
                ang = 2.0 * math.pi * i / k
                raw.append((int(round(r_in * math.cos(ang))), int(round(r_in * math.sin(ang)))))
            for i in range(k):
                ang = 2.0 * math.pi * (i + 0.08) / k
                raw.append((int(round(r_out * math.cos(ang))), int(round(r_out * math.sin(ang)))))
            pts = jitter_to_general_position(raw, seed=sv, max_jitter=5)
            ctx = GeometryContext(pts)
            hole_edges = make_hole_triangulation_edges(pts, A)
            spoke = {canon_edge(A[0], B[0])}
            forced = set(ctx.hull_edges) | hole_edges | spoke
            t0, t1 = build_swirl_triangulations(ctx, forced, set(A), set(B))
            if t0 != t1 and ((t0 & t1) - ctx.hull_edges):
                out.append((f"ann2_k{k}_rat{str(ratio).replace('.', 'p')}", pts, t0, t1))

            if ratio in (1.3, 1.8, 2.5, 4.0, 8.0, 20.0):
                rng_2 = random.Random(sv + 700)
                t0_m, t1_m = build_max_crossing_pair(ctx, forced, rng_2, t0_init=t0, restarts=6)
                if t0_m != t1_m and ((t0_m & t1_m) - ctx.hull_edges):
                    out.append((f"ann2_mc_k{k}_rat{str(ratio).replace('.', 'p')}", pts, t0_m, t1_m))

            # Also unlock interior of hole A (ONLY spoke locked!)
            if k <= 8 and ratio in (1.3, 2.5, 8.0):
                forced2 = set(ctx.hull_edges) | spoke
                t0_2, t1_2 = build_swirl_triangulations(ctx, forced2, set(A), set(B))
                if t0_2 != t1_2 and ((t0_2 & t1_2) - ctx.hull_edges):
                    out.append((f"ann2_spokeonly_k{k}_rat{str(ratio).replace('.', 'p')}", pts, t0_2, t1_2))
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description="Dehn-Twist Cut-Annulus single-threaded probe.")
    parser.add_argument("--out", type=Path, default=Path("artifacts/seeds_annulus_twist.json"))
    parser.add_argument("--max-depth", type=int, default=14)
    args = parser.parse_args()

    t_start = time.time()
    all_insts: list[tuple[str, list[Point], frozenset[Edge], frozenset[Edge]]] = []
    all_insts.extend(generate_three_ring_annuli())
    all_insts.extend(generate_star_walled_periodic_double_chain())
    all_insts.extend(generate_thin_obstacle_annuli())
    all_insts.extend(generate_two_ring_ratio_sweep())

    print(f"Built {len(all_insts)} Dehn-twist cut-annulus instances. Probing single-threaded...")
    hot_seeds: list[dict] = []
    ge5 = 0
    crit_hits = 0
    core_hits = 0
    ce_count = 0

    for name, pts, t0, t1 in all_insts:
        ctx = GeometryContext(pts)
        t_i = time.time()
        ell, rf = exact_parallel_distance_sat(ctx, t0, t1, preserve_happy=False, max_depth=args.max_depth)
        if ell < 5:
            continue
        ge5 += 1
        is_ce, crit_idxs, _, core_sz = analyze_crit_and_core(ctx, t0, t1, ell)
        dt = time.time() - t_i

        # Natural max consecutive broken happy rounds
        ih = sorted((t0 & t1) - ctx.hull_edges)
        max_run = 0
        assert rf.triangulations is not None
        for h in ih:
            r = 0
            for ti in rf.triangulations:
                if h not in ti:
                    r += 1
                    max_run = max(max_run, r)
                else:
                    r = 0

        if is_ce:
            ce_count += 1
            ts = int(time.time())
            ce_path = Path(f"artifacts/witness_raw_{ts}_annulus.json")
            ce_path.write_text(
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
            print(f"  [!!! COUNTEREXAMPLE !!!] {name} n={ctx.n} ell={ell} -> FROZEN TO {ce_path}")
            hot_seeds.append(make_seed_record(name, pts, t0, t1))
            continue

        if crit_idxs:
            crit_hits += 1
        if core_sz is not None:
            core_hits += 1

        tag = "CRIT" if crit_idxs else ("CORE" if core_sz is not None else "ok  ")
        if crit_idxs or (core_sz is not None and core_sz <= 8) or ell >= 6:
            print(
                f"  [{tag}] {name:42s} n={ctx.n:2d} h={ctx.h:2d} ih={len(ih):2d} "
                f"ell={ell:2d} run={max_run:2d} crit={len(crit_idxs)} |Core|={core_sz} ({dt:.2f}s)"
            )
        if crit_idxs or (core_sz is not None and core_sz <= 10) or (ell >= 6 and max_run >= 4):
            hot_seeds.append(make_seed_record(name, pts, t0, t1))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(hot_seeds, indent=2) + "\n", encoding="utf-8")
    print(
        f"Annulus probe done in {time.time() - t_start:.1f}s: total={len(all_insts)}, "
        f"ell>=5: {ge5}, crit_nontriv>=1: {crit_hits}, core_exists: {core_hits}, "
        f"CEs: {ce_count}, saved {len(hot_seeds)} seeds -> {args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
