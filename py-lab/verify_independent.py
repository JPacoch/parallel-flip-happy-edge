#!/usr/bin/env python3
"""Independent exact-integer verifier and from-scratch PySAT encoder for the
Parallel-Flip Happy Edge Conjecture (SoCG 2026, Conjecture 3).

Written strictly from mathematical definitions in brief.md, using arbitrary-precision
Python `int` geometry everywhere (zero floats).
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

from pysat.solvers import Solver

Point = tuple[int, int]
Edge = tuple[int, int]  # canonical (u, v) with 0 <= u < v < n
Triangle = tuple[int, int, int]  # canonical sorted (a, b, c) with a < b < c


def _choose_cadical_name() -> str:
    """Select Cadical195 if available in python-sat, else Cadical153."""
    for name in ("cadical195", "cadical153"):
        try:
            with Solver(name=name):
                return name
        except Exception:
            continue
    raise RuntimeError("No CaDiCaL solver (cadical195/cadical153) found in python-sat")


CADICAL_SOLVER_NAME = _choose_cadical_name()


# ---------------------------------------------------------------------------
# Exact Integer Geometry
# ---------------------------------------------------------------------------


def require_exact_int(val: object, label: str = "value") -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{label} must be an exact int, got {type(val).__name__}: {val!r}")
    return val


def parse_points(raw_points: Sequence[Sequence[object]]) -> list[Point]:
    if not isinstance(raw_points, (list, tuple)) or len(raw_points) < 3:
        raise ValueError("points must be a list of at least 3 [x, y] integer pairs")
    pts: list[Point] = []
    for idx, p in enumerate(raw_points):
        if not isinstance(p, (list, tuple)) or len(p) != 2:
            raise ValueError(f"point[{idx}] must have length 2: {p!r}")
        x = require_exact_int(p[0], f"points[{idx}][0]")
        y = require_exact_int(p[1], f"points[{idx}][1]")
        pts.append((x, y))
    return pts


def canon_edge(u: int, v: int, n: int | None = None) -> Edge:
    u = require_exact_int(u, "edge[0]")
    v = require_exact_int(v, "edge[1]")
    if u == v:
        raise ValueError(f"Self-loop edge ({u}, {v}) is invalid")
    if n is not None and not (0 <= u < n and 0 <= v < n):
        raise ValueError(f"Edge ({u}, {v}) out of vertex range [0, {n})")
    return (u, v) if u < v else (v, u)


def parse_edges(
    raw_edges: Sequence[Sequence[object]],
    n: int,
    require_canonical: bool = False,
) -> frozenset[Edge]:
    edges: set[Edge] = set()
    for idx, raw in enumerate(raw_edges):
        if not isinstance(raw, (list, tuple)) or len(raw) != 2:
            raise ValueError(f"edge[{idx}] must be [u, v]: {raw!r}")
        u = require_exact_int(raw[0], f"edge[{idx}][0]")
        v = require_exact_int(raw[1], f"edge[{idx}][1]")
        if require_canonical and not (0 <= u < v < n):
            raise ValueError(f"edge[{idx}] = [{u}, {v}] is not canonical 0 <= u < v < {n}")
        e = canon_edge(u, v, n)
        if e in edges:
            raise ValueError(f"Duplicate edge {e} in triangulation")
        edges.add(e)
    return frozenset(edges)


def orient2d(a: Point, b: Point, c: Point) -> int:
    """Exact 2x2 determinant: >0 CCW, <0 CW, ==0 collinear."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def check_general_position(points: Sequence[Point]) -> tuple[bool, str]:
    """Verify n >= 3, all points distinct, and no three points collinear."""
    n = len(points)
    if n < 3:
        return False, f"Need at least 3 points, got {n}"
    if len(set(points)) != n:
        return False, "Duplicate point coordinates found"
    for i in range(n):
        pi = points[i]
        for j in range(i + 1, n):
            pj = points[j]
            for k in range(j + 1, n):
                if orient2d(pi, pj, points[k]) == 0:
                    return False, f"Collinear triple of indices ({i}, {j}, {k})"
    return True, "ok"


def segments_properly_cross(points: Sequence[Point], e1: Edge, e2: Edge) -> bool:
    """Exact strict interior-interior crossing test for segments e1 and e2.

    Assumes points are in general position (though also exact if collinearity
    never produces strictly opposite nonzero signs). Shared endpoints return False.
    """
    a, b = e1
    c, d = e2
    if a == c or a == d or b == c or b == d:
        return False
    pa, pb, pc, pd = points[a], points[b], points[c], points[d]
    o1 = orient2d(pa, pb, pc)
    o2 = orient2d(pa, pb, pd)
    if (o1 > 0 and o2 > 0) or (o1 < 0 and o2 < 0) or o1 == 0 or o2 == 0:
        return False
    o3 = orient2d(pc, pd, pa)
    o4 = orient2d(pc, pd, pb)
    if (o3 > 0 and o4 > 0) or (o3 < 0 and o4 < 0) or o3 == 0 or o4 == 0:
        return False
    return True


def convex_hull_ccw(points: Sequence[Point]) -> list[int]:
    """Andrew's monotone chain with exact integer orient2d. Returns CCW hull indices."""
    n = len(points)
    order = sorted(range(n), key=lambda i: (points[i][0], points[i][1]))
    lower: list[int] = []
    for i in order:
        while len(lower) >= 2 and orient2d(points[lower[-2]], points[lower[-1]], points[i]) <= 0:
            lower.pop()
        lower.append(i)
    upper: list[int] = []
    for i in reversed(order):
        while len(upper) >= 2 and orient2d(points[upper[-2]], points[upper[-1]], points[i]) <= 0:
            upper.pop()
        upper.append(i)
    return lower[:-1] + upper[:-1]


def convex_hull_edges(points: Sequence[Point]) -> frozenset[Edge]:
    hull = convex_hull_ccw(points)
    m = len(hull)
    return frozenset(canon_edge(hull[i], hull[(i + 1) % m]) for i in range(m))


def hull_twice_area(points: Sequence[Point], hull: Sequence[int]) -> int:
    """Exact 2 * Area(conv(S)) via exact integer orient2d fan from hull[0]."""
    p0 = points[hull[0]]
    total = 0
    for i in range(1, len(hull) - 1):
        total += orient2d(p0, points[hull[i]], points[hull[i + 1]])
    return total


def point_in_triangle_closed(points: Sequence[Point], p_idx: int, a: int, b: int, c: int) -> bool:
    """True iff points[p_idx] lies inside or on the boundary of triangle (a, b, c)."""
    pa, pb, pc, pp = points[a], points[b], points[c], points[p_idx]
    area2 = orient2d(pa, pb, pc)
    if area2 == 0:
        raise ValueError(f"Degenerate triangle ({a}, {b}, {c})")
    if area2 < 0:
        pb, pc = pc, pb
    return (
        orient2d(pa, pb, pp) >= 0
        and orient2d(pb, pc, pp) >= 0
        and orient2d(pc, pa, pp) >= 0
    )


def is_empty_convex_quad_direct(
    points: Sequence[Point],
    u: int,
    v: int,
    u2: int,
    v2: int,
) -> tuple[bool, tuple[int, int, int, int] | None]:
    """Directly verify (without bitmasks) that {u, v, u2, v2} forms an empty
    strictly convex quadrilateral with crossing diagonals (u, v) and (u2, v2).

    Returns (True, ccw_cycle) where ccw_cycle is (u, a, v, b) in strictly CCW order,
    or (False, None).
    """
    if len({u, v, u2, v2}) != 4:
        return False, None
    pu, pv = points[u], points[v]
    # Try both assignments (a, b) = (u2, v2) and (v2, u2) so (u, a, v, b) is CCW
    for a, b in ((u2, v2), (v2, u2)):
        pa, pb = points[a], points[b]
        if (
            orient2d(pu, pa, pv) > 0
            and orient2d(pa, pv, pb) > 0
            and orient2d(pv, pb, pu) > 0
            and orient2d(pb, pu, pa) > 0
        ):
            # Check emptiness over all other points in S
            for p_idx, pp in enumerate(points):
                if p_idx in (u, a, v, b):
                    continue
                if (
                    orient2d(pu, pa, pp) >= 0
                    and orient2d(pa, pv, pp) >= 0
                    and orient2d(pv, pb, pp) >= 0
                    and orient2d(pb, pu, pp) >= 0
                ):
                    return False, None
            return True, (u, a, v, b)
    return False, None


@dataclass(frozen=True)
class DirectedFlip:
    """Directed unit flip replacing old_edge (u, v) by new_edge (u2, v2) inside
    an empty strictly convex quadrilateral with CCW boundary (u, a, v, b)."""

    old_edge: Edge  # (u, v) with u < v
    new_edge: Edge  # (u2, v2) with u2 < v2
    boundary_edges: tuple[Edge, Edge, Edge, Edge]  # sorted canonical boundary edges
    ccw_quad: tuple[int, int, int, int]  # (u, a, v, b) strictly CCW
    old_triangles: tuple[Triangle, Triangle]  # two sorted triangles sharing old_edge


class GeometryContext:
    """Precomputed exact-integer geometry structures for a point set in general position."""

    def __init__(self, points: Sequence[Point]) -> None:
        self.points: list[Point] = list(points)
        self.n: int = len(self.points)
        ok, msg = check_general_position(self.points)
        if not ok:
            raise ValueError(f"Points not in general position: {msg}")

        self.hull: list[int] = convex_hull_ccw(self.points)
        self.h: int = len(self.hull)
        self.hull_edges: frozenset[Edge] = frozenset(
            canon_edge(self.hull[i], self.hull[(i + 1) % self.h]) for i in range(self.h)
        )
        self.expected_edge_count: int = 3 * self.n - 3 - self.h
        self.expected_tri_count: int = 2 * self.n - 2 - self.h
        self.hull_area2: int = hull_twice_area(self.points, self.hull)

        self.all_edges: list[Edge] = [
            (u, v) for u in range(self.n) for v in range(u + 1, self.n)
        ]
        self.edge_to_idx: dict[Edge, int] = {e: i for i, e in enumerate(self.all_edges)}

        # Exact integer half-plane bitmasks: bit p is 1 iff orient2d(a, b, p) > 0.
        n = self.n
        pts = self.points
        left_mask: list[list[int]] = [[0] * n for _ in range(n)]
        for a in range(n):
            pa = pts[a]
            for b in range(a + 1, n):
                pb = pts[b]
                lm_ab = 0
                lm_ba = 0
                for p in range(n):
                    if p == a or p == b:
                        continue
                    o = orient2d(pa, pb, pts[p])
                    if o > 0:
                        lm_ab |= 1 << p
                    else:
                        # General position guarantees o != 0, so o < 0 -> left of (b, a)
                        lm_ba |= 1 << p
                left_mask[a][b] = lm_ab
                left_mask[b][a] = lm_ba
        self.left_mask: list[list[int]] = left_mask

        # Enumerate all directed flips over all empty strictly convex quadrilaterals.
        self.flips: list[DirectedFlip] = self._enumerate_flips()
        self.flips_removing: dict[Edge, list[int]] = {e: [] for e in self.all_edges}
        self.flips_adding: dict[Edge, list[int]] = {e: [] for e in self.all_edges}
        self.flip_lookup: dict[tuple[Edge, Edge], int] = {}
        for idx, fl in enumerate(self.flips):
            self.flips_removing[fl.old_edge].append(idx)
            self.flips_adding[fl.new_edge].append(idx)
            self.flip_lookup[(fl.old_edge, fl.new_edge)] = idx

    def is_empty_triangle_ccw(self, a: int, b: int, c: int) -> bool:
        """Assumes orient2d(a, b, c) > 0."""
        lm = self.left_mask
        return (lm[a][b] & lm[b][c] & lm[c][a]) == 0

    def _enumerate_flips(self) -> list[DirectedFlip]:
        n = self.n
        pts = self.points
        lm = self.left_mask
        flips: list[DirectedFlip] = []

        for u in range(n):
            pu = pts[u]
            for v in range(u + 1, n):
                pv = pts[v]
                # Collect vertices a strictly right of u->v (i.e. orient2d(u, a, v) > 0)
                # forming an empty CCW triangle (u, a, v).
                right_mask = lm[v][u]
                left_m = lm[u][v]

                empty_a: list[int] = []
                m = right_mask
                while m:
                    lsb = m & -m
                    a = lsb.bit_length() - 1
                    m ^= lsb
                    if (lm[u][a] & lm[a][v] & right_mask) == 0:
                        empty_a.append(a)

                if not empty_a:
                    continue

                empty_b: list[int] = []
                m = left_m
                while m:
                    lsb = m & -m
                    b = lsb.bit_length() - 1
                    m ^= lsb
                    if (lm[v][b] & lm[b][u] & left_m) == 0:
                        empty_b.append(b)

                if not empty_b:
                    continue

                for a in empty_a:
                    pa = pts[a]
                    for b in empty_b:
                        pb = pts[b]
                        # Strict convexity of CCW quad (u, a, v, b):
                        # orient2d(u, a, v) > 0 and orient2d(v, b, u) > 0 already hold.
                        if orient2d(pa, pv, pb) > 0 and orient2d(pb, pu, pa) > 0:
                            # Belt-and-suspenders quad emptiness check
                            if (lm[u][a] & lm[a][v] & lm[v][b] & lm[b][u]) == 0:
                                new_e = (a, b) if a < b else (b, a)
                                bnd = tuple(
                                    sorted(
                                        (
                                            canon_edge(u, a),
                                            canon_edge(a, v),
                                            canon_edge(v, b),
                                            canon_edge(b, u),
                                        )
                                    )
                                )
                                t1 = tuple(sorted((u, v, a)))
                                t2 = tuple(sorted((u, v, b)))
                                tris = (t1, t2) if t1 < t2 else (t2, t1)
                                flips.append(
                                    DirectedFlip(
                                        old_edge=(u, v),
                                        new_edge=new_e,
                                        boundary_edges=bnd,  # type: ignore[arg-type]
                                        ccw_quad=(u, a, v, b),
                                        old_triangles=tris,  # type: ignore[arg-type]
                                    )
                                )
        return flips

    def validate_triangulation(
        self,
        edges: frozenset[Edge],
        direct_check: bool = False,
    ) -> tuple[bool, str, dict[Edge, list[Triangle]]]:
        """Rigorously verify that `edges` is a valid planar triangulation of `self.points`.

        Checks:
        1. Exact edge count == 3n - 3 - h.
        2. Every convex hull edge is present.
        3. No two edges properly cross.
        4. Extract all empty triangles formed by triples of edges in T; verify:
           - Exact triangle count == 2n - 2 - h.
           - Sum of 2*Area(triangle) == 2*Area(conv(S)).
           - Every hull edge lies on exactly 1 empty triangle, every interior edge on 2.
        Returns (ok, reason, edge_to_triangles).
        """
        if len(edges) != self.expected_edge_count:
            return (
                False,
                f"Expected {self.expected_edge_count} edges (3n-3-h), got {len(edges)}",
                {},
            )

        missing_hull = self.hull_edges - edges
        if missing_hull:
            return False, f"Missing convex hull edges: {sorted(missing_hull)}", {}

        edge_list = sorted(edges)
        for i in range(len(edge_list)):
            e1 = edge_list[i]
            for j in range(i + 1, len(edge_list)):
                e2 = edge_list[j]
                if segments_properly_cross(self.points, e1, e2):
                    return False, f"Edges {e1} and {e2} properly cross", {}

        # Extract all empty triangular faces of T.
        adj: list[set[int]] = [set() for _ in range(self.n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)

        triangles: list[Triangle] = []
        edge_tris: dict[Edge, list[Triangle]] = {e: [] for e in edges}
        total_area2 = 0
        pts = self.points

        for a in range(self.n):
            nbrs_a = sorted(v for v in adj[a] if v > a)
            for idx_b, b in enumerate(nbrs_a):
                for c in nbrs_a[idx_b + 1 :]:
                    if c not in adj[b]:
                        continue
                    o = orient2d(pts[a], pts[b], pts[c])
                    if o > 0:
                        ccw = (a, b, c)
                        area2 = o
                    else:
                        ccw = (a, c, b)
                        area2 = -o

                    if direct_check:
                        empty = True
                        for p in range(self.n):
                            if p in (a, b, c):
                                continue
                            if point_in_triangle_closed(pts, p, ccw[0], ccw[1], ccw[2]):
                                empty = False
                                break
                    else:
                        empty = self.is_empty_triangle_ccw(ccw[0], ccw[1], ccw[2])

                    if empty:
                        tri: Triangle = (a, b, c)
                        triangles.append(tri)
                        total_area2 += area2
                        edge_tris[(a, b)].append(tri)
                        edge_tris[(a, c)].append(tri)
                        edge_tris[(b, c)].append(tri)

        if len(triangles) != self.expected_tri_count:
            return (
                False,
                f"Expected {self.expected_tri_count} empty triangles (2n-2-h), got {len(triangles)}",
                {},
            )
        if total_area2 != self.hull_area2:
            return (
                False,
                f"Triangle area sum {total_area2} != convex hull area {self.hull_area2}",
                {},
            )
        for e, tlist in edge_tris.items():
            expected_inc = 1 if e in self.hull_edges else 2
            if len(tlist) != expected_inc:
                return (
                    False,
                    f"Edge {e} has {len(tlist)} incident empty triangles (expected {expected_inc})",
                    {},
                )

        return True, "ok", edge_tris

    def verify_parallel_flip(
        self,
        t_curr: frozenset[Edge],
        t_next: frozenset[Edge],
        edge_tris_curr: dict[Edge, list[Triangle]] | None = None,
        explicit_flips: Sequence[tuple[Edge, Edge]] | None = None,
        direct_check: bool = False,
    ) -> tuple[bool, str, list[tuple[Edge, Edge]]]:
        """Verify that `t_next` is obtained from `t_curr` by a valid parallel flip
        (allowing no-op F = empty).

        Returns (ok, reason, inferred_flips) where inferred_flips is sorted [(old_e, new_e)].
        """
        if edge_tris_curr is None:
            ok, msg, edge_tris_curr = self.validate_triangulation(t_curr, direct_check=direct_check)
            if not ok:
                return False, f"t_curr invalid: {msg}", []

        removed = sorted(t_curr - t_next)
        added = t_next - t_curr

        if len(removed) != len(added):
            return (
                False,
                f"|removed|={len(removed)} != |added|={len(added)}",
                [],
            )

        if not removed:
            # No-op parallel flip F = empty
            if explicit_flips is not None and len(explicit_flips) != 0:
                return False, f"No-op transition expected 0 explicit flips, got {len(explicit_flips)}", []
            return True, "ok", []

        used_triangles: set[Triangle] = set()
        inferred: list[tuple[Edge, Edge]] = []
        produced_new_edges: set[Edge] = set()

        for old_e in removed:
            u, v = old_e
            if old_e in self.hull_edges:
                return False, f"Cannot flip convex hull edge {old_e}", []
            inc = edge_tris_curr.get(old_e, [])
            if len(inc) != 2:
                return False, f"Removed edge {old_e} does not have 2 incident triangles", []
            tri1, tri2 = inc
            if tri1 in used_triangles or tri2 in used_triangles:
                return (
                    False,
                    f"Parallel flip conflict: edge {old_e} shares a triangle with another flipped edge",
                    [],
                )
            used_triangles.add(tri1)
            used_triangles.add(tri2)

            opp1 = (set(tri1) - {u, v}).pop()
            opp2 = (set(tri2) - {u, v}).pop()
            new_e = canon_edge(opp1, opp2)

            if direct_check:
                ok_q, _ = is_empty_convex_quad_direct(self.points, u, v, opp1, opp2)
                if not ok_q:
                    return False, f"Flip {old_e} -> {new_e} is not an empty strictly convex quad", []
            else:
                if (old_e, new_e) not in self.flip_lookup:
                    return False, f"Flip {old_e} -> {new_e} is not a valid empty convex quad flip", []

            if new_e not in added:
                return False, f"Expected new diagonal {new_e} for flipped edge {old_e} not in t_next \\ t_curr", []
            if new_e in produced_new_edges:
                return False, f"Duplicate new diagonal {new_e} produced in parallel flip", []
            produced_new_edges.add(new_e)
            inferred.append((old_e, new_e))

        if produced_new_edges != added:
            return (
                False,
                f"Produced new edges {sorted(produced_new_edges)} != added edges {sorted(added)}",
                [],
            )

        if explicit_flips is not None:
            norm_explicit = sorted(
                (canon_edge(oe[0], oe[1], self.n), canon_edge(ne[0], ne[1], self.n))
                for oe, ne in explicit_flips
            )
            if norm_explicit != inferred:
                return (
                    False,
                    f"Explicit flips {norm_explicit} do not match inferred flips {inferred}",
                    [],
                )

        return True, "ok", inferred

    def verify_parallel_path(
        self,
        triangulations: Sequence[frozenset[Edge]],
        flips_per_round: Sequence[Sequence[tuple[Edge, Edge]]] | None = None,
        direct_check: bool = False,
    ) -> tuple[bool, str, list[list[tuple[Edge, Edge]]]]:
        """Verify an entire sequence T_0, T_1, ..., T_ell is a valid parallel flip path."""
        if not triangulations:
            return False, "Empty triangulation sequence", []
        if flips_per_round is not None and len(flips_per_round) != len(triangulations) - 1:
            return (
                False,
                f"flips_per_round length {len(flips_per_round)} != {len(triangulations) - 1}",
                [],
            )

        edge_tris_list: list[dict[Edge, list[Triangle]]] = []
        for idx, tri in enumerate(triangulations):
            ok, msg, et = self.validate_triangulation(tri, direct_check=direct_check)
            if not ok:
                return False, f"T_{idx} is not a valid triangulation: {msg}", []
            edge_tris_list.append(et)

        all_inferred: list[list[tuple[Edge, Edge]]] = []
        for i in range(len(triangulations) - 1):
            exp_f = flips_per_round[i] if flips_per_round is not None else None
            ok, msg, inf = self.verify_parallel_flip(
                triangulations[i],
                triangulations[i + 1],
                edge_tris_curr=edge_tris_list[i],
                explicit_flips=exp_f,
                direct_check=direct_check,
            )
            if not ok:
                return False, f"Step {i} -> {i + 1} invalid: {msg}", []
            all_inferred.append(inf)

        return True, "ok", all_inferred


# ---------------------------------------------------------------------------
# Independent From-Scratch PySAT Encoder (Minimal Clauses 1–5 + Happy Units)
# ---------------------------------------------------------------------------


@dataclass
class SatResult:
    sat: bool
    triangulations: list[frozenset[Edge]] | None = None
    flips: list[list[tuple[Edge, Edge]]] | None = None
    num_vars: int = 0
    num_clauses: int = 0


def build_cnf(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    ell: int,
    preserve_happy: bool,
) -> tuple[list[list[int]], dict[tuple[Edge, int], int], dict[tuple[int, int], int], int]:
    """Build minimal CNF directly from brief.md Clauses 1–5.

    When preserve_happy=True, adds:
      - Unit clause [+e(u, v, i)] for every happy edge (u, v) in t0 & t_target, all i in 0..ell.
      - Unit clause [-e(u, v, i)] for every edge (u, v) that strictly properly crosses
        at least one happy edge, all i in 0..ell.

    No Clause 6, no Clause 7 (Theorem 1 pruning). Allows F = empty no-op steps.
    """
    if ell < 0:
        raise ValueError(f"ell must be >= 0, got {ell}")

    edge_var: dict[tuple[Edge, int], int] = {}
    flip_var: dict[tuple[int, int], int] = {}
    next_var = 1

    for i in range(ell + 1):
        for e in ctx.all_edges:
            edge_var[(e, i)] = next_var
            next_var += 1

    for i in range(ell):
        for f_idx in range(len(ctx.flips)):
            flip_var[(f_idx, i)] = next_var
            next_var += 1

    clauses: list[list[int]] = []

    # Clause 1: Initial and target states
    for e in ctx.all_edges:
        clauses.append([edge_var[(e, 0)] if e in t0 else -edge_var[(e, 0)]])
        clauses.append([edge_var[(e, ell)] if e in t_target else -edge_var[(e, ell)]])

    # Clauses 2, 3, 4: For each step i and each directed flip f = (old -> new)
    for i in range(ell):
        for f_idx, fl in enumerate(ctx.flips):
            fv = flip_var[(f_idx, i)]
            # Clause 2: f => old_edge(i) and all 4 boundary edges(i)
            clauses.append([-fv, edge_var[(fl.old_edge, i)]])
            for be in fl.boundary_edges:
                clauses.append([-fv, edge_var[(be, i)]])

            # Clause 3: f => new_edge(i+1) and all 4 boundary edges(i+1)
            clauses.append([-fv, edge_var[(fl.new_edge, i + 1)]])
            for be in fl.boundary_edges:
                clauses.append([-fv, edge_var[(be, i + 1)]])

            # Clause 4: f => not old_edge(i+1)
            clauses.append([-fv, -edge_var[(fl.old_edge, i + 1)]])

    # Clause 5: Edge changes require flips (BOTH directions: disappearing and appearing)
    for i in range(ell):
        for e in ctx.all_edges:
            ei = edge_var[(e, i)]
            ei1 = edge_var[(e, i + 1)]
            # Disappearing: e(i) & ~e(i+1) => OR_{f removing e} f(i)
            rem_lits = [flip_var[(f_idx, i)] for f_idx in ctx.flips_removing[e]]
            clauses.append([-ei, ei1] + rem_lits)
            # Appearing: ~e(i) & e(i+1) => OR_{f adding e} f(i)
            add_lits = [flip_var[(f_idx, i)] for f_idx in ctx.flips_adding[e]]
            clauses.append([ei, -ei1] + add_lits)

    if preserve_happy:
        happy_edges = sorted(t0 & t_target)
        happy_set = set(happy_edges)
        crossing_happy: list[Edge] = []
        for e in ctx.all_edges:
            if e in happy_set:
                continue
            for he in happy_edges:
                if segments_properly_cross(ctx.points, e, he):
                    crossing_happy.append(e)
                    break

        for i in range(ell + 1):
            for he in happy_edges:
                clauses.append([edge_var[(he, i)]])
            for ce in crossing_happy:
                clauses.append([-edge_var[(ce, i)]])

    return clauses, edge_var, flip_var, next_var - 1


def solve_sat_depth(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    ell: int,
    preserve_happy: bool,
    verify_model: bool = True,
    direct_check: bool = False,
) -> SatResult:
    """Solve SAT_free(ell) or SAT_happy(ell) from scratch in PySAT (CaDiCaL)."""
    clauses, edge_var, flip_var, num_vars = build_cnf(ctx, t0, t_target, ell, preserve_happy)
    with Solver(name=CADICAL_SOLVER_NAME, bootstrap_with=clauses) as solver:
        sat = solver.solve()
        if not sat:
            return SatResult(sat=False, num_vars=num_vars, num_clauses=len(clauses))
        model_raw = solver.get_model()
        assert model_raw is not None
        true_vars = {lit for lit in model_raw if lit > 0}

    triangulations: list[frozenset[Edge]] = []
    for i in range(ell + 1):
        ti = frozenset(e for e in ctx.all_edges if edge_var[(e, i)] in true_vars)
        triangulations.append(ti)

    flips: list[list[tuple[Edge, Edge]]] = []
    for i in range(ell):
        step_flips = [
            (ctx.flips[f_idx].old_edge, ctx.flips[f_idx].new_edge)
            for f_idx in range(len(ctx.flips))
            if flip_var[(f_idx, i)] in true_vars
        ]
        flips.append(step_flips)

    if verify_model:
        if triangulations[0] != t0 or triangulations[-1] != t_target:
            raise AssertionError("SAT model endpoints do not match t0 / t_target")
        ok, msg, _ = ctx.verify_parallel_path(
            triangulations,
            flips_per_round=flips,
            direct_check=direct_check,
        )
        if not ok:
            raise AssertionError(f"SAT model failed independent geometric verification: {msg}")
        if preserve_happy:
            happy = t0 & t_target
            for step_idx, ti in enumerate(triangulations):
                if not happy.issubset(ti):
                    raise AssertionError(f"SAT_happy model broke happy edge at step {step_idx}")

    return SatResult(
        sat=True,
        triangulations=triangulations,
        flips=flips,
        num_vars=num_vars,
        num_clauses=len(clauses),
    )


def exact_parallel_distance_sat(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    preserve_happy: bool,
    max_depth: int = 32,
    verify_model: bool = True,
) -> tuple[int, SatResult]:
    """Compute exact d_p^free or d_p^happy by iterative deepening ell = 0, 1, 2, ..."""
    for ell in range(max_depth + 1):
        res = solve_sat_depth(
            ctx, t0, t_target, ell, preserve_happy=preserve_happy, verify_model=verify_model
        )
        if res.sat:
            return ell, res
    raise RuntimeError(f"Exceeded max_depth={max_depth} without finding path")


# ---------------------------------------------------------------------------
# Independent Brute-Force BFS Ground Truth (for small n <= 7 self-testing)
# ---------------------------------------------------------------------------


def bfs_parallel_distance(
    ctx: GeometryContext,
    t0: frozenset[Edge],
    t_target: frozenset[Edge],
    preserve_happy: bool = False,
) -> int:
    """Exact non-SAT BFS shortest parallel flip distance for small point sets."""
    if t0 == t_target:
        return 0
    happy = (t0 & t_target) if preserve_happy else frozenset()

    visited: set[frozenset[Edge]] = {t0}
    queue: deque[tuple[frozenset[Edge], int]] = deque([(t0, 0)])

    while queue:
        curr, dist = queue.popleft()
        ok, msg, edge_tris = ctx.validate_triangulation(curr)
        assert ok, msg

        # Enumerate triangles with integer indices 0..k-1
        tri_to_bit: dict[Triangle, int] = {}
        for tlist in edge_tris.values():
            for tri in tlist:
                if tri not in tri_to_bit:
                    tri_to_bit[tri] = 1 << len(tri_to_bit)

        # Collect flippable edges in curr
        flippable: list[tuple[Edge, Edge, int]] = []
        for e in sorted(curr):
            if e in ctx.hull_edges or e in happy:
                continue
            tri1, tri2 = edge_tris[e]
            u, v = e
            opp1 = (set(tri1) - {u, v}).pop()
            opp2 = (set(tri2) - {u, v}).pop()
            new_e = canon_edge(opp1, opp2)
            if (e, new_e) in ctx.flip_lookup:
                flippable.append((e, new_e, tri_to_bit[tri1] | tri_to_bit[tri2]))

        # Backtrack over all non-empty triangle-disjoint subsets of flippable edges
        # (no-op F = empty yields curr which is already visited).
        m = len(flippable)
        neighbors: list[frozenset[Edge]] = []

        def backtrack(idx: int, used_mask: int, rem: list[Edge], add: list[Edge]) -> None:
            if idx == m:
                if rem:
                    nxt = (curr - frozenset(rem)) | frozenset(add)
                    neighbors.append(nxt)
                return
            # Option 1: skip flippable[idx]
            backtrack(idx + 1, used_mask, rem, add)
            # Option 2: take flippable[idx] if triangle-disjoint
            oe, ne, tmask = flippable[idx]
            if (used_mask & tmask) == 0:
                rem.append(oe)
                add.append(ne)
                backtrack(idx + 1, used_mask | tmask, rem, add)
                rem.pop()
                add.pop()

        backtrack(0, 0, [], [])

        for nxt in neighbors:
            if nxt == t_target:
                return dist + 1
            if nxt not in visited:
                visited.add(nxt)
                queue.append((nxt, dist + 1))

    raise RuntimeError("Target triangulation unreachable in BFS")


# ---------------------------------------------------------------------------
# CLI Modes: --check-batch, --verify-witness, --solve-file
# ---------------------------------------------------------------------------


def _extract_expected_int(case: dict, keys: Sequence[str], required: bool = True) -> int | None:
    for k in keys:
        if k in case and case[k] is not None:
            return require_exact_int(case[k], k)
    if required:
        raise KeyError(f"None of expected keys {keys} found in case {case.get('name', '<unnamed>')}")
    return None


def cmd_check_batch(path: Path, max_depth: int = 32) -> int:
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, dict):
        cases = data.get("cases") or data.get("instances")
        if not isinstance(cases, list):
            raise ValueError("JSON dict must contain a 'cases' or 'instances' list")
    elif isinstance(data, list):
        cases = data
    else:
        raise ValueError("Batch JSON must be a list of case objects")

    discrepancies = 0
    counterexamples: list[str] = []

    for idx, case in enumerate(cases):
        name = str(case.get("name", f"case_{idx}"))
        points = parse_points(case["points"])
        ctx = GeometryContext(points)
        t0 = parse_edges(case["t0"], ctx.n)
        t_target = parse_edges(case["t_target"], ctx.n)

        ok0, msg0, _ = ctx.validate_triangulation(t0)
        if not ok0:
            print(f"[FAIL] {name}: invalid t0: {msg0}", file=sys.stderr)
            discrepancies += 1
            continue
        ok1, msg1, _ = ctx.validate_triangulation(t_target)
        if not ok1:
            print(f"[FAIL] {name}: invalid t_target: {msg1}", file=sys.stderr)
            discrepancies += 1
            continue

        exp_free = _extract_expected_int(
            case, ("expected_d_free", "bfs_d_free", "d_free", "sat_d_free"), required=True
        )
        exp_happy = _extract_expected_int(
            case, ("expected_d_happy", "bfs_d_happy", "d_happy", "sat_d_happy"), required=True
        )

        got_free, _ = exact_parallel_distance_sat(
            ctx, t0, t_target, preserve_happy=False, max_depth=max_depth
        )
        got_happy, _ = exact_parallel_distance_sat(
            ctx, t0, t_target, preserve_happy=True, max_depth=max_depth
        )

        # Also cross-check optional secondary expected fields if present
        extra_mismatch: list[str] = []
        for field, got_val in (
            ("sat_d_free", got_free),
            ("rust_d_free", got_free),
            ("cert_d_happy", got_happy),
            ("sat_d_happy", got_happy),
            ("rust_d_happy", got_happy),
        ):
            if field in case and case[field] is not None:
                v = require_exact_int(case[field], field)
                if v != got_val:
                    extra_mismatch.append(f"{field}={v} != py={got_val}")

        if got_free != exp_free or got_happy != exp_happy or extra_mismatch:
            print(
                f"[MISMATCH] {name}: expected=({exp_free}, {exp_happy}), "
                f"py_sat=({got_free}, {got_happy}) {' '.join(extra_mismatch)}",
                file=sys.stderr,
            )
            discrepancies += 1

        if got_free < got_happy:
            counterexamples.append(f"{name} (d_free={got_free} < d_happy={got_happy})")

    print(
        f"Checked {len(cases)} cases with PySAT ({CADICAL_SOLVER_NAME}): "
        f"{len(cases) - discrepancies}/{len(cases)} exact matches, {discrepancies} discrepancies."
    )
    if counterexamples:
        print("COUNTEREXAMPLES DETECTED:", ", ".join(counterexamples))
    return 0 if discrepancies == 0 else 1


def _parse_optional_flips(
    raw_flips: Sequence[object],
    n: int,
) -> list[list[tuple[Edge, Edge]]]:
    parsed_rounds: list[list[tuple[Edge, Edge]]] = []
    for rnd in raw_flips:
        assert isinstance(rnd, (list, tuple))
        round_flips: list[tuple[Edge, Edge]] = []
        for fl in rnd:
            if isinstance(fl, dict):
                oe = canon_edge(fl["old"][0], fl["old"][1], n)
                ne = canon_edge(fl["new"][0], fl["new"][1], n)
            elif isinstance(fl, (list, tuple)) and len(fl) == 2 and isinstance(fl[0], (list, tuple)):
                oe = canon_edge(fl[0][0], fl[0][1], n)
                ne = canon_edge(fl[1][0], fl[1][1], n)
            elif isinstance(fl, (list, tuple)) and len(fl) == 4:
                oe = canon_edge(fl[0], fl[1], n)
                ne = canon_edge(fl[2], fl[3], n)
            else:
                raise ValueError(f"Unrecognized flip format: {fl!r}")
            round_flips.append((oe, ne))
        parsed_rounds.append(round_flips)
    return parsed_rounds


def cmd_verify_witness(path: Path, find_d_happy: bool = False, max_depth: int = 32) -> int:
    data = json.loads(path.read_text(encoding="utf-8"))
    name = str(data.get("name", path.stem))
    points = parse_points(data["points"])

    ok_gp, msg_gp = check_general_position(points)
    if not ok_gp:
        print(f"[FAIL] {name}: general position failed: {msg_gp}", file=sys.stderr)
        return 1

    ctx = GeometryContext(points)
    t0 = parse_edges(data["t0"], ctx.n)
    t_target = parse_edges(data["t_target"], ctx.n)

    ok0, msg0, _ = ctx.validate_triangulation(t0, direct_check=True)
    if not ok0:
        print(f"[FAIL] {name}: invalid t0: {msg0}", file=sys.stderr)
        return 1
    ok1, msg1, _ = ctx.validate_triangulation(t_target, direct_check=True)
    if not ok1:
        print(f"[FAIL] {name}: invalid t_target: {msg1}", file=sys.stderr)
        return 1

    raw_path = data.get("path") or data.get("triangulations") or data.get("free_states")
    raw_flips = data.get("flips") or data.get("free_flips")

    if raw_path is not None:
        tri_seq = [parse_edges(t, ctx.n) for t in raw_path]
        if tri_seq[0] != t0:
            print(f"[FAIL] {name}: path[0] != t0", file=sys.stderr)
            return 1
        if tri_seq[-1] != t_target:
            print(f"[FAIL] {name}: path[-1] != t_target", file=sys.stderr)
            return 1
        explicit_flips = _parse_optional_flips(raw_flips, ctx.n) if raw_flips is not None else None
        ok_p, msg_p, inferred_flips = ctx.verify_parallel_path(
            tri_seq, flips_per_round=explicit_flips, direct_check=True
        )
        if not ok_p:
            print(f"[FAIL] {name}: invalid parallel flip path: {msg_p}", file=sys.stderr)
            return 1
        ell_star = len(tri_seq) - 1
    else:
        ell_star, res_free = exact_parallel_distance_sat(
            ctx, t0, t_target, preserve_happy=False, max_depth=max_depth, verify_model=True
        )
        assert res_free.triangulations is not None and res_free.flips is not None
        tri_seq = res_free.triangulations
        inferred_flips = res_free.flips
        ok_p, msg_p, _ = ctx.verify_parallel_path(
            tri_seq, flips_per_round=inferred_flips, direct_check=True
        )
        if not ok_p:
            print(f"[FAIL] {name}: extracted free path failed direct check: {msg_p}", file=sys.stderr)
            return 1

    claimed_ell = _extract_expected_int(data, ("ell_star", "ell", "d_free"), required=False)
    if claimed_ell is not None and claimed_ell != ell_star:
        print(
            f"[FAIL] {name}: claimed ell_star={claimed_ell} != verified path length {ell_star}",
            file=sys.stderr,
        )
        return 1

    happy_edges = t0 & t_target
    interior_happy = happy_edges - ctx.hull_edges
    broken_happy = sorted(
        he for he in happy_edges if any(he not in ti for ti in tri_seq)
    )

    # Independent from-scratch SAT_happy(ell_star) check
    res_happy = solve_sat_depth(
        ctx, t0, t_target, ell_star, preserve_happy=True, verify_model=True, direct_check=True
    )
    if res_happy.sat:
        print(
            f"[NOT A COUNTEREXAMPLE] {name}: SAT_happy(ell*={ell_star}) is SAT! "
            f"A happy-preserving path of length {ell_star} exists.",
            file=sys.stderr,
        )
        return 1

    # Also check if ell_star is strictly minimal (SAT_free(ell_star - 1) UNSAT)
    is_minimal_free = True
    if ell_star > 0:
        prev_free = solve_sat_depth(
            ctx, t0, t_target, ell_star - 1, preserve_happy=False, verify_model=False
        )
        is_minimal_free = not prev_free.sat

    d_happy_msg = f"> {ell_star}"
    if find_d_happy:
        d_happy, _ = exact_parallel_distance_sat(
            ctx, t0, t_target, preserve_happy=True, max_depth=max_depth
        )
        d_happy_msg = f"= {d_happy}"

    print(
        f"[VERIFIED COUNTEREXAMPLE] {name}: n={ctx.n}, h={ctx.h}, "
        f"interior_happy={len(interior_happy)}, broken_happy={broken_happy}, "
        f"verified_free_path_len={ell_star} (strict_min={is_minimal_free}), "
        f"SAT_happy({ell_star})=UNSAT ({res_happy.num_vars} vars, {res_happy.num_clauses} clauses, "
        f"solver={CADICAL_SOLVER_NAME}), d_happy {d_happy_msg}"
    )
    return 0


def cmd_solve_file(path: Path, max_depth: int = 16) -> int:
    data = json.loads(path.read_text(encoding="utf-8"))
    instances = data if isinstance(data, list) else [data]
    ce_count = 0
    for idx, inst in enumerate(instances):
        name = str(inst.get("name", f"inst_{idx}"))
        points = parse_points(inst["points"])
        ctx = GeometryContext(points)
        t0 = parse_edges(inst["t0"], ctx.n, require_canonical=True)
        t_target = parse_edges(inst["t_target"], ctx.n, require_canonical=True)
        ok0, msg0, _ = ctx.validate_triangulation(t0)
        ok1, msg1, _ = ctx.validate_triangulation(t_target)
        if not ok0 or not ok1:
            print(f"[INVALID] {name}: t0=({ok0},{msg0}) t_target=({ok1},{msg1})", file=sys.stderr)
            return 1
        interior_happy = sorted((t0 & t_target) - ctx.hull_edges)
        d_free, _ = exact_parallel_distance_sat(ctx, t0, t_target, False, max_depth=max_depth)
        res_h = solve_sat_depth(ctx, t0, t_target, d_free, preserve_happy=True)
        tag = "COUNTEREXAMPLE!!!" if not res_h.sat else "happy-ok"
        if not res_h.sat:
            ce_count += 1
        print(
            f"{name}: n={ctx.n} h={ctx.h} int_happy={len(interior_happy)} "
            f"d_free={d_free} SAT_happy(d_free)={'SAT' if res_h.sat else 'UNSAT'} [{tag}]"
        )
    print(f"Summary: {len(instances)} instances validated; counterexamples found: {ce_count}")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent exact-integer geometry & PySAT verifier for Conjecture 3."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--check-batch",
        type=Path,
        help="JSON batch of {name, points, t0, t_target, expected_d_free, expected_d_happy} cases",
    )
    group.add_argument(
        "--verify-witness",
        type=Path,
        help="JSON candidate counterexample witness for full Gate 2 independent verification",
    )
    group.add_argument(
        "--solve-file",
        type=Path,
        help="Validate and solve one or more {name, points, t0, t_target} JSON instances",
    )
    parser.add_argument(
        "--max-depth",
        type=int,
        default=32,
        help="Maximum parallel flip depth for iterative SAT search (default: 32)",
    )
    parser.add_argument(
        "--find-d-happy",
        action="store_true",
        help="In --verify-witness mode, also compute exact d_p^happy after confirming UNSAT at ell*",
    )
    args = parser.parse_args(argv)

    if args.check_batch is not None:
        return cmd_check_batch(args.check_batch, max_depth=args.max_depth)
    if args.verify_witness is not None:
        return cmd_verify_witness(
            args.verify_witness, find_d_happy=args.find_d_happy, max_depth=args.max_depth
        )
    if args.solve_file is not None:
        return cmd_solve_file(args.solve_file, max_depth=args.max_depth)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
