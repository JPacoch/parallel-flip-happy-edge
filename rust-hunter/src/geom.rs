use rand::seq::SliceRandom;
use rand::Rng;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

/// Safe coordinate magnitude bound (10^18 < 2^60), ensuring orient2d in i128 never overflows:
/// |dx|, |dy| <= 2 * 10^18 < 2^61, so |dx * dy| < 2^122 and |dx1*dy2 - dy1*dx2| < 2^123 < i128::MAX.
pub const MAX_COORD: i64 = 1_000_000_000_000_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Point {
    pub x: i64,
    pub y: i64,
}

impl Point {
    #[inline]
    pub const fn new(x: i64, y: i64) -> Self {
        Self { x, y }
    }

    #[inline]
    pub const fn from_arr(a: [i64; 2]) -> Self {
        Self { x: a[0], y: a[1] }
    }

    #[inline]
    pub const fn to_arr(self) -> [i64; 2] {
        [self.x, self.y]
    }
}

/// Exact orientation predicate using i128 arithmetic (zero floating point).
/// Returns:
///   > 0 if (a, b, c) makes a strictly counter-clockwise (left) turn,
///   < 0 if (a, b, c) makes a strictly clockwise (right) turn,
///   = 0 if a, b, c are collinear.
#[inline]
pub fn orient2d(a: Point, b: Point, c: Point) -> i128 {
    let abx = (b.x as i128)
        .checked_sub(a.x as i128)
        .expect("orient2d dx overflow");
    let aby = (b.y as i128)
        .checked_sub(a.y as i128)
        .expect("orient2d dy overflow");
    let acx = (c.x as i128)
        .checked_sub(a.x as i128)
        .expect("orient2d dx overflow");
    let acy = (c.y as i128)
        .checked_sub(a.y as i128)
        .expect("orient2d dy overflow");
    let p1 = abx
        .checked_mul(acy)
        .expect("orient2d mul overflow: coordinates exceed safe bound");
    let p2 = aby
        .checked_mul(acx)
        .expect("orient2d mul overflow: coordinates exceed safe bound");
    p1.checked_sub(p2)
        .expect("orient2d sub overflow: coordinates exceed safe bound")
}

/// Canonical edge representation with u < v.
pub type Edge = (usize, usize);

#[inline]
pub fn canon_edge(u: usize, v: usize) -> Edge {
    debug_assert_ne!(u, v, "self-loop edge");
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

/// 0-based index of canonical edge (u, v) (with u < v < n) in lexicographical order.
#[inline]
pub fn edge_index(n: usize, u: usize, v: usize) -> usize {
    let (a, b) = canon_edge(u, v);
    debug_assert!(b < n);
    a * (2 * n - a - 1) / 2 + (b - a - 1)
}

/// All M = n*(n-1)/2 canonical edges (u, v) with 0 <= u < v < n in lexicographical order.
pub fn all_canonical_edges(n: usize) -> Vec<Edge> {
    let mut res = Vec::with_capacity(n * n.saturating_sub(1) / 2);
    for u in 0..n {
        for v in (u + 1)..n {
            res.push((u, v));
        }
    }
    res
}

/// Verify strict general position:
/// - at least 3 points
/// - all coordinates within [-MAX_COORD, MAX_COORD]
/// - no duplicate points
/// - no three points collinear (orient2d != 0 for all i < j < k)
pub fn check_general_position(points: &[Point]) -> Result<(), String> {
    let n = points.len();
    if n < 3 {
        return Err(format!("Need at least 3 points, got {}", n));
    }
    for (i, p) in points.iter().enumerate() {
        if p.x.unsigned_abs() > MAX_COORD as u64 || p.y.unsigned_abs() > MAX_COORD as u64 {
            return Err(format!(
                "Point {} ({}, {}) exceeds safe coordinate bound {}",
                i, p.x, p.y, MAX_COORD
            ));
        }
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if points[i] == points[j] {
                return Err(format!("Duplicate points at indices {} and {}", i, j));
            }
        }
    }
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                if orient2d(points[i], points[j], points[k]) == 0 {
                    return Err(format!(
                        "Collinear triple detected: ({}, {}, {}) = ({:?}, {:?}, {:?})",
                        i, j, k, points[i], points[j], points[k]
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Returns true iff segments ab and cd strictly (properly) cross in their open interiors.
/// Shares-endpoint segments return false. Uses strictly sign comparisons (zero multiplication overflow).
#[inline]
pub fn segments_properly_cross(points: &[Point], a: usize, b: usize, c: usize, d: usize) -> bool {
    if a == b || c == d || a == c || a == d || b == c || b == d {
        return false;
    }
    let pa = points[a];
    let pb = points[b];
    let pc = points[c];
    let pd = points[d];
    let o1 = orient2d(pa, pb, pc);
    let o2 = orient2d(pa, pb, pd);
    let opposite_ab = (o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0);
    if !opposite_ab {
        return false;
    }
    let o3 = orient2d(pc, pd, pa);
    let o4 = orient2d(pc, pd, pb);
    (o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0)
}

/// Returns true iff point w lies inside or on the boundary of triangle (a, b, c).
/// Works regardless of triangle orientation (CW or CCW).
#[inline]
pub fn point_in_or_on_triangle(points: &[Point], a: usize, b: usize, c: usize, w: usize) -> bool {
    let pa = points[a];
    let pb = points[b];
    let pc = points[c];
    let pw = points[w];
    let tri_orient = orient2d(pa, pb, pc);
    if tri_orient > 0 {
        orient2d(pa, pb, pw) >= 0 && orient2d(pb, pc, pw) >= 0 && orient2d(pc, pa, pw) >= 0
    } else if tri_orient < 0 {
        orient2d(pa, pb, pw) <= 0 && orient2d(pb, pc, pw) <= 0 && orient2d(pc, pa, pw) <= 0
    } else {
        // Degenerate collinear triangle; treat conservatively
        true
    }
}

/// Returns true iff (u, v) -> (u2, v2) (with u < v, u2 < v2, disjoint) forms a strictly convex
/// empty quadrilateral in `points`, with diagonals uv and u2v2 properly crossing and no other
/// vertex of `points` lying inside or on the boundary of the quadrilateral.
pub fn is_empty_convex_quad(
    points: &[Point],
    u: usize,
    v: usize,
    u2: usize,
    v2: usize,
) -> bool {
    let n = points.len();
    if !(u < v && u2 < v2 && v < n && v2 < n) {
        return false;
    }
    if u == u2 || u == v2 || v == u2 || v == v2 {
        return false;
    }
    if !segments_properly_cross(points, u, v, u2, v2) {
        return false;
    }

    // Determine exact CCW cyclic boundary order (a, b, c, d)
    let o = orient2d(points[u], points[v], points[u2]);
    let (a, b, c, d) = if o < 0 {
        (u, u2, v, v2)
    } else if o > 0 {
        (u, v2, v, u2)
    } else {
        return false;
    };

    // Explicitly verify all 4 CCW boundary turns are strictly positive
    if orient2d(points[a], points[b], points[c]) <= 0
        || orient2d(points[b], points[c], points[d]) <= 0
        || orient2d(points[c], points[d], points[a]) <= 0
        || orient2d(points[d], points[a], points[b]) <= 0
    {
        return false;
    }

    // Check emptiness: no other vertex w lies inside or on the boundary of convex quad (a, b, c, d)
    let pa = points[a];
    let pb = points[b];
    let pc = points[c];
    let pd = points[d];
    for (w, &pw) in points.iter().enumerate() {
        if w == a || w == b || w == c || w == d {
            continue;
        }
        if orient2d(pa, pb, pw) >= 0
            && orient2d(pb, pc, pw) >= 0
            && orient2d(pc, pd, pw) >= 0
            && orient2d(pd, pa, pw) >= 0
        {
            return false;
        }
    }
    true
}

/// Exact convex hull via Andrew's monotone chain. Returns vertex indices in CCW order.
pub fn convex_hull(points: &[Point]) -> Vec<usize> {
    let n = points.len();
    if n <= 1 {
        return (0..n).collect();
    }
    let mut idxs: Vec<usize> = (0..n).collect();
    idxs.sort_by_key(|&i| (points[i].x, points[i].y));

    let mut lower: Vec<usize> = Vec::with_capacity(n);
    for &i in &idxs {
        while lower.len() >= 2 {
            let a = lower[lower.len() - 2];
            let b = lower[lower.len() - 1];
            if orient2d(points[a], points[b], points[i]) <= 0 {
                lower.pop();
            } else {
                break;
            }
        }
        lower.push(i);
    }

    let mut upper: Vec<usize> = Vec::with_capacity(n);
    for &i in idxs.iter().rev() {
        while upper.len() >= 2 {
            let a = upper[upper.len() - 2];
            let b = upper[upper.len() - 1];
            if orient2d(points[a], points[b], points[i]) <= 0 {
                upper.pop();
            } else {
                break;
            }
        }
        upper.push(i);
    }

    lower.pop();
    upper.pop();
    lower.extend(upper);
    lower
}

#[inline]
pub fn sorted_triangle(a: usize, b: usize, c: usize) -> [usize; 3] {
    let mut t = [a, b, c];
    t.sort_unstable();
    t
}

/// A directed unit flip replacing diagonal `old_edge = (old_u, old_v)` with `new_edge = (new_u, new_v)`
/// inside an empty convex quadrilateral of `PointSet`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct DirectedFlip {
    pub old_u: usize,
    pub old_v: usize,
    pub new_u: usize,
    pub new_v: usize,
    pub old_edge: usize,
    pub new_edge: usize,
    /// Boundary edges in fixed canonical order:
    /// [canon(old_u, new_u), canon(old_u, new_v), canon(old_v, new_u), canon(old_v, new_v)].
    pub boundary: [usize; 4],
    /// The two triangles of the quadrilateral prior to the flip (each sorted, and pair sorted).
    pub triangles: [[usize; 3]; 2],
}

impl DirectedFlip {
    #[inline]
    pub fn shares_triangle_with(&self, other: &DirectedFlip) -> bool {
        self.triangles[0] == other.triangles[0]
            || self.triangles[0] == other.triangles[1]
            || self.triangles[1] == other.triangles[0]
            || self.triangles[1] == other.triangles[1]
    }
}

/// A validated finite point set in strict general position, with precomputed edges, crossings,
/// convex hull, and empty convex quadrilateral directed flips.
#[derive(Debug, Clone)]
pub struct PointSet {
    pub points: Vec<Point>,
    pub n: usize,
    pub edges: Vec<Edge>,
    pub hull: Vec<usize>,
    pub hull_edges: Vec<usize>,
    pub expected_tri_edges: usize,
    /// Flattened M x M proper-crossing lookup matrix.
    pub cross_matrix: Vec<bool>,
    /// For each edge e, sorted list of edges properly crossing e.
    pub crossings: Vec<Vec<usize>>,
    /// All valid empty convex quadrilateral directed flips sorted canonically by (old_u, old_v, new_u, new_v).
    pub flips: Vec<DirectedFlip>,
    /// For each edge e, ascending list of flip indices removing e (`fl.old_edge == e`).
    pub flips_removing: Vec<Vec<usize>>,
    /// For each edge e, ascending list of flip indices creating e (`fl.new_edge == e`).
    pub flips_creating: Vec<Vec<usize>>,
    /// For each flip fl1, list of flips fl2 > fl1 that share a triangle or share old_edge.
    pub flip_conflicts: Vec<Vec<usize>>,
}

impl PointSet {
    pub fn new(points: Vec<Point>) -> Result<Self, String> {
        check_general_position(&points)?;
        let n = points.len();
        let edges = all_canonical_edges(n);
        let m = edges.len();

        let hull = convex_hull(&points);
        let h = hull.len();
        let mut hull_edges: Vec<usize> = (0..h)
            .map(|i| edge_index(n, hull[i], hull[(i + 1) % h]))
            .collect();
        hull_edges.sort_unstable();
        let expected_tri_edges = 3 * n - 3 - h;

        let mut cross_matrix = vec![false; m * m];
        let mut crossings = vec![Vec::new(); m];
        for e1 in 0..m {
            let (a, b) = edges[e1];
            for e2 in (e1 + 1)..m {
                let (c, d) = edges[e2];
                if segments_properly_cross(&points, a, b, c, d) {
                    cross_matrix[e1 * m + e2] = true;
                    cross_matrix[e2 * m + e1] = true;
                    crossings[e1].push(e2);
                    crossings[e2].push(e1);
                }
            }
        }

        // Canonical enumeration of directed flips: check each unordered crossing pair (e1 < e2) ONCE,
        // preserving exact lexicographical order by (old_edge, new_edge) == (old_u, old_v, new_u, new_v)!
        let mut empty_crossings = vec![Vec::new(); m];
        for e1 in 0..m {
            let (u, v) = edges[e1];
            for &e2 in &crossings[e1] {
                if e2 <= e1 {
                    continue;
                }
                let (u2, v2) = edges[e2];
                if is_empty_convex_quad(&points, u, v, u2, v2) {
                    empty_crossings[e1].push(e2);
                    empty_crossings[e2].push(e1);
                }
            }
        }

        let mut flips = Vec::new();
        let mut flips_removing = vec![Vec::new(); m];
        let mut flips_creating = vec![Vec::new(); m];

        for old_e in 0..m {
            let (u, v) = edges[old_e];
            for &new_e in &empty_crossings[old_e] {
                let (u2, v2) = edges[new_e];
                let b0 = edge_index(n, u, u2);
                let b1 = edge_index(n, u, v2);
                let b2 = edge_index(n, v, u2);
                let b3 = edge_index(n, v, v2);
                let t1 = sorted_triangle(u, v, u2);
                let t2 = sorted_triangle(u, v, v2);
                let triangles = if t1 < t2 { [t1, t2] } else { [t2, t1] };
                let fl_idx = flips.len();
                flips.push(DirectedFlip {
                    old_u: u,
                    old_v: v,
                    new_u: u2,
                    new_v: v2,
                    old_edge: old_e,
                    new_edge: new_e,
                    boundary: [b0, b1, b2, b3],
                    triangles,
                });
                flips_removing[old_e].push(fl_idx);
                flips_creating[new_e].push(fl_idx);
            }
        }

        // Fast O(k * avg_deg) triangle-bucket conflict graph (bit-for-bit identical sorted lists!)
        let k = flips.len();
        let mut tri_to_flips: std::collections::HashMap<[usize; 3], Vec<usize>> =
            std::collections::HashMap::with_capacity(k);
        for (idx, fl) in flips.iter().enumerate() {
            tri_to_flips.entry(fl.triangles[0]).or_default().push(idx);
            tri_to_flips.entry(fl.triangles[1]).or_default().push(idx);
        }
        let mut flip_conflicts = vec![Vec::new(); k];
        for i in 0..k {
            let fi = flips[i];
            let mut nbrs: Vec<usize> = Vec::new();
            for &j in &flips_removing[fi.old_edge] {
                if j > i {
                    nbrs.push(j);
                }
            }
            for t in &fi.triangles {
                if let Some(list) = tri_to_flips.get(t) {
                    for &j in list {
                        if j > i {
                            nbrs.push(j);
                        }
                    }
                }
            }
            nbrs.sort_unstable();
            nbrs.dedup();
            flip_conflicts[i] = nbrs;
        }

        Ok(Self {
            points,
            n,
            edges,
            hull,
            hull_edges,
            expected_tri_edges,
            cross_matrix,
            crossings,
            flips,
            flips_removing,
            flips_creating,
            flip_conflicts,
        })
    }

    #[inline]
    pub fn num_edges(&self) -> usize {
        self.edges.len()
    }

    #[inline]
    pub fn crosses(&self, e1: usize, e2: usize) -> bool {
        self.cross_matrix[e1 * self.edges.len() + e2]
    }

    #[inline]
    pub fn is_hull_edge(&self, e: usize) -> bool {
        self.hull_edges.binary_search(&e).is_ok()
    }

    #[inline]
    pub fn is_non_convex(&self) -> bool {
        self.hull.len() < self.n
    }

    #[inline]
    pub fn edge_idx(&self, u: usize, v: usize) -> usize {
        edge_index(self.n, u, v)
    }

    /// Number of edges in `tri` that properly cross `e`.
    pub fn crossing_count(&self, e: usize, tri: &Triangulation) -> usize {
        let m = self.edges.len();
        let row = &self.cross_matrix[e * m..(e + 1) * m];
        tri.edges.iter().filter(|&&te| row[te]).count()
    }

    /// Rigorous verification that `sorted_edges` is a valid triangulation of `self`
    /// (maximal planar straight-line graph on `self.points`).
    pub fn verify_triangulation(&self, sorted_edges: &[usize]) -> Result<(), String> {
        let m = self.edges.len();
        for w in sorted_edges.windows(2) {
            if w[0] >= w[1] {
                return Err("Triangulation edge list is not strictly sorted / contains duplicates".into());
            }
        }
        if let Some(&last) = sorted_edges.last() {
            if last >= m {
                return Err(format!("Edge index {} out of bounds (M={})", last, m));
            }
        }

        if sorted_edges.len() != self.expected_tri_edges {
            return Err(format!(
                "Edge count mismatch: got {}, expected 3n - 3 - h = {}",
                sorted_edges.len(),
                self.expected_tri_edges
            ));
        }

        // Check every convex hull edge is present
        for &he in &self.hull_edges {
            if sorted_edges.binary_search(&he).is_err() {
                return Err(format!(
                    "Missing convex hull edge {:?} (idx {})",
                    self.edges[he], he
                ));
            }
        }

        // Planarity: no two edges properly cross
        for i in 0..sorted_edges.len() {
            let e1 = sorted_edges[i];
            for &e2 in &sorted_edges[(i + 1)..] {
                if self.crosses(e1, e2) {
                    return Err(format!(
                        "Crossing edges in triangulation: {:?} and {:?}",
                        self.edges[e1], self.edges[e2]
                    ));
                }
            }
        }

        // Explicit maximality: every non-edge must properly cross at least one edge of the triangulation
        let mut present = vec![false; m];
        for &e in sorted_edges {
            present[e] = true;
        }
        for e in 0..m {
            if !present[e] {
                let row = &self.cross_matrix[e * m..(e + 1) * m];
                let blocked = sorted_edges.iter().any(|&te| row[te]);
                if !blocked {
                    return Err(format!(
                        "Non-maximal edge set: edge {:?} does not cross any edge of triangulation",
                        self.edges[e]
                    ));
                }
            }
        }

        Ok(())
    }

    /// Extract all empty triangles formed by a valid triangulation (each as sorted [a, b, c]).
    pub fn extract_triangles(&self, tri: &Triangulation) -> Vec<[usize; 3]> {
        let m = self.edges.len();
        let mut present = vec![false; m];
        for &e in &tri.edges {
            present[e] = true;
        }
        let mut tris = Vec::new();
        for a in 0..self.n {
            for b in (a + 1)..self.n {
                if !present[edge_index(self.n, a, b)] {
                    continue;
                }
                for c in (b + 1)..self.n {
                    if !present[edge_index(self.n, a, c)] || !present[edge_index(self.n, b, c)] {
                        continue;
                    }
                    // Verify triangle (a, b, c) is empty (contains no other vertex of S)
                    let mut empty = true;
                    for w in 0..self.n {
                        if w == a || w == b || w == c {
                            continue;
                        }
                        if point_in_or_on_triangle(&self.points, a, b, c, w) {
                            empty = false;
                            break;
                        }
                    }
                    if empty {
                        tris.push([a, b, c]);
                    }
                }
            }
        }
        tris
    }

    /// Doubled area of convex hull (positive i128).
    pub fn hull_doubled_area(&self) -> i128 {
        let h = self.hull.len();
        if h < 3 {
            return 0;
        }
        let p0 = self.points[self.hull[0]];
        let mut sum: i128 = 0;
        for i in 1..(h - 1) {
            sum += orient2d(p0, self.points[self.hull[i]], self.points[self.hull[i + 1]]);
        }
        sum.abs()
    }
}

/// Validated triangulation represented as sorted canonical edge indices.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Triangulation {
    pub edges: Vec<usize>,
}

impl Triangulation {
    /// Construct and rigorously verify from sorted canonical edge indices.
    pub fn from_edge_indices(ps: &PointSet, mut edges: Vec<usize>) -> Result<Self, String> {
        edges.sort_unstable();
        ps.verify_triangulation(&edges)?;
        Ok(Self { edges })
    }

    /// Construct and rigorously verify from raw vertex pairs `[[u, v], ...]`.
    pub fn from_raw_edges(ps: &PointSet, raw: &[[usize; 2]]) -> Result<Self, String> {
        let mut indices = Vec::with_capacity(raw.len());
        let mut seen = HashSet::with_capacity(raw.len());
        for &[u, v] in raw {
            if u >= ps.n || v >= ps.n || u == v {
                return Err(format!("Invalid edge [{}, {}] for n={}", u, v, ps.n));
            }
            let idx = ps.edge_idx(u, v);
            if !seen.insert(idx) {
                return Err(format!("Duplicate edge [{}, {}]", u, v));
            }
            indices.push(idx);
        }
        Self::from_edge_indices(ps, indices)
    }

    #[inline]
    pub fn has_edge(&self, e: usize) -> bool {
        self.edges.binary_search(&e).is_ok()
    }

    pub fn to_raw_edges(&self, ps: &PointSet) -> Vec<[usize; 2]> {
        self.edges
            .iter()
            .map(|&e| {
                let (u, v) = ps.edges[e];
                [u, v]
            })
            .collect()
    }

    /// Happy edges shared between `self` and `other` (sorted canonical edge indices).
    pub fn happy_edges(&self, other: &Triangulation) -> Vec<usize> {
        let mut res = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < self.edges.len() && j < other.edges.len() {
            match self.edges[i].cmp(&other.edges[j]) {
                std::cmp::Ordering::Equal => {
                    res.push(self.edges[i]);
                    i += 1;
                    j += 1;
                }
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
            }
        }
        res
    }

    /// Interior happy edges (happy edges not on the convex hull).
    pub fn interior_happy_edges(&self, other: &Triangulation, ps: &PointSet) -> Vec<usize> {
        self.happy_edges(other)
            .into_iter()
            .filter(|&e| !ps.is_hull_edge(e))
            .collect()
    }
}

/// Generate a random point set in strict general position with integer coordinates in `[-bound, bound]`.
/// If `require_non_convex` is true (requires `n >= 4`), ensures at least one interior point (`hull.len() < n`).
pub fn random_point_set(
    n: usize,
    bound: i64,
    require_non_convex: bool,
    rng: &mut impl Rng,
) -> PointSet {
    assert!(n >= 3);
    assert!(!require_non_convex || n >= 4);
    loop {
        let mut pts: Vec<Point> = Vec::with_capacity(n);
        while pts.len() < n {
            let p = Point::new(rng.gen_range(-bound..=bound), rng.gen_range(-bound..=bound));
            let mut ok = true;
            for i in 0..pts.len() {
                if pts[i] == p {
                    ok = false;
                    break;
                }
                for j in (i + 1)..pts.len() {
                    if orient2d(pts[i], pts[j], p) == 0 {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            if ok {
                pts.push(p);
            }
        }
        if let Ok(ps) = PointSet::new(pts) {
            if !require_non_convex || ps.is_non_convex() {
                return ps;
            }
        }
    }
}

/// Generate a random valid triangulation of `ps`, optionally forcing a crossing-free set of `forced_edges`
/// (which will always be included along with all convex hull edges).
pub fn random_triangulation_with_forced(
    ps: &PointSet,
    forced_edges: &[usize],
    rng: &mut impl Rng,
) -> Result<Triangulation, String> {
    let m = ps.num_edges();
    let mut chosen: Vec<usize> = ps.hull_edges.clone();
    let mut chosen_mask = vec![false; m];
    for &he in &chosen {
        chosen_mask[he] = true;
    }

    for &fe in forced_edges {
        if fe >= m {
            return Err(format!("Forced edge {} out of bounds", fe));
        }
        if chosen_mask[fe] {
            continue;
        }
        for &ce in &chosen {
            if ps.crosses(fe, ce) {
                return Err(format!(
                    "Forced edge {:?} crosses already-chosen edge {:?}",
                    ps.edges[fe], ps.edges[ce]
                ));
            }
        }
        chosen.push(fe);
        chosen_mask[fe] = true;
    }

    let mut candidates: Vec<usize> = (0..m).filter(|&e| !chosen_mask[e]).collect();
    candidates.shuffle(rng);

    for e in candidates {
        if chosen.len() == ps.expected_tri_edges {
            break;
        }
        let row = &ps.cross_matrix[e * m..(e + 1) * m];
        if !chosen.iter().any(|&ce| row[ce]) {
            chosen.push(e);
            chosen_mask[e] = true;
        }
    }

    Triangulation::from_edge_indices(ps, chosen)
}

/// Generate a random valid triangulation of `ps`.
pub fn random_triangulation(ps: &PointSet, rng: &mut impl Rng) -> Triangulation {
    random_triangulation_with_forced(ps, &[], rng)
        .expect("greedy completion on general-position point set always succeeds")
}

/// Shared JSON instance format exchanged between `rust-hunter`, `py-lab`, and `verifier`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InstanceJson {
    pub name: String,
    pub points: Vec<[i64; 2]>,
    pub t0: Vec<[usize; 2]>,
    pub t_target: Vec<[usize; 2]>,
}

impl InstanceJson {
    pub fn parse(&self) -> Result<(PointSet, Triangulation, Triangulation), String> {
        let pts: Vec<Point> = self.points.iter().copied().map(Point::from_arr).collect();
        let ps = PointSet::new(pts)?;
        let t0 = Triangulation::from_raw_edges(&ps, &self.t0)?;
        let t_target = Triangulation::from_raw_edges(&ps, &self.t_target)?;
        Ok((ps, t0, t_target))
    }

    pub fn from_parts(
        name: impl Into<String>,
        ps: &PointSet,
        t0: &Triangulation,
        t_target: &Triangulation,
    ) -> Self {
        Self {
            name: name.into(),
            points: ps.points.iter().map(|p| p.to_arr()).collect(),
            t0: t0.to_raw_edges(ps),
            t_target: t_target.to_raw_edges(ps),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn test_orient2d_exact_large_i64() {
        // Coordinates near 10^15 where f64 loses precision (f64 mantissa is 53 bits ~ 9e15)
        let base: i64 = 1_000_000_000_000_000;
        let a = Point::new(base, base);
        let b = Point::new(base + 1, base + 1);
        let c_left = Point::new(base + 2, base + 3);
        let c_collinear = Point::new(base + 2, base + 2);
        let c_right = Point::new(base + 3, base + 2);
        assert_eq!(orient2d(a, b, c_left), 1);
        assert_eq!(orient2d(a, b, c_collinear), 0);
        assert_eq!(orient2d(a, b, c_right), -1);
    }

    #[test]
    fn test_general_position_rejects_collinear_and_duplicates() {
        let col = vec![Point::new(0, 0), Point::new(2, 2), Point::new(5, 5)];
        assert!(check_general_position(&col).is_err());

        let dup = vec![
            Point::new(0, 0),
            Point::new(1, 0),
            Point::new(0, 1),
            Point::new(1, 0),
        ];
        assert!(check_general_position(&dup).is_err());
    }

    #[test]
    fn test_empty_convex_quad_rejects_interior_and_boundary_point() {
        // Square with center point inside: outer square (0,1,2,3) is NOT empty,
        // while the two sub-quads using 3 corners + interior point (5,4) ARE empty convex quads!
        let pts = vec![
            Point::new(0, 0),
            Point::new(10, 0),
            Point::new(10, 10),
            Point::new(0, 10),
            Point::new(5, 4), // slightly off both diagonals so general position holds
        ];
        let ps = PointSet::new(pts).unwrap();
        assert!(!is_empty_convex_quad(&ps.points, 0, 2, 1, 3));
        assert!(!is_empty_convex_quad(&ps.points, 1, 3, 0, 2));
        // (0,2) with (3,4) and (1,3) with (2,4) are valid empty convex quads => 4 directed flips
        assert!(is_empty_convex_quad(&ps.points, 0, 2, 3, 4));
        assert!(is_empty_convex_quad(&ps.points, 1, 3, 2, 4));
        assert_eq!(ps.flips.len(), 4);

        // Also test boundary point rejection directly in is_empty_convex_quad (even before general-position filter)
        let pts_boundary = vec![
            Point::new(0, 0),
            Point::new(10, 0),
            Point::new(10, 10),
            Point::new(0, 10),
            Point::new(5, 0), // lies directly on boundary edge (0,1)
        ];
        assert!(!is_empty_convex_quad(&pts_boundary, 0, 2, 1, 3));

        // Convex square with no interior point: exactly 2 directed flips (0,2)->(1,3) and (1,3)->(0,2)
        let sq = vec![
            Point::new(0, 0),
            Point::new(10, 0),
            Point::new(10, 10),
            Point::new(0, 10),
        ];
        let ps_sq = PointSet::new(sq).unwrap();
        assert!(is_empty_convex_quad(&ps_sq.points, 0, 2, 1, 3));
        assert!(is_empty_convex_quad(&ps_sq.points, 1, 3, 0, 2));
        assert_eq!(ps_sq.flips.len(), 2);

        // Non-convex dart (point 3 inside triangle (0,1,2)): zero empty convex quads
        let dart = vec![
            Point::new(0, 0),
            Point::new(10, 0),
            Point::new(5, 10),
            Point::new(5, 3),
        ];
        let ps_dart = PointSet::new(dart).unwrap();
        assert_eq!(ps_dart.hull.len(), 3);
        assert_eq!(ps_dart.expected_tri_edges, 6);
        assert!(ps_dart.flips.is_empty());
    }

    #[test]
    fn test_triangulation_verifier_and_triangle_areas() {
        let mut rng = StdRng::seed_from_u64(42);
        for n in 4..=12 {
            let ps = random_point_set(n, 500, true, &mut rng);
            let h = ps.hull.len();
            assert!(h < n);
            let tri = random_triangulation(&ps, &mut rng);
            assert!(ps.verify_triangulation(&tri.edges).is_ok());
            let tris = ps.extract_triangles(&tri);
            assert_eq!(tris.len(), 2 * n - 2 - h);
            let area_sum: i128 = tris
                .iter()
                .map(|&[a, b, c]| orient2d(ps.points[a], ps.points[b], ps.points[c]).abs())
                .sum();
            assert_eq!(area_sum, ps.hull_doubled_area());

            // Removing an edge must fail verification
            let mut missing = tri.edges.clone();
            missing.pop();
            assert!(ps.verify_triangulation(&missing).is_err());
        }
    }

    #[test]
    fn test_edge_index_roundtrip() {
        for n in 3..=20 {
            let edges = all_canonical_edges(n);
            assert_eq!(edges.len(), n * (n - 1) / 2);
            for (idx, &(u, v)) in edges.iter().enumerate() {
                assert_eq!(edge_index(n, u, v), idx);
                assert_eq!(edge_index(n, v, u), idx);
            }
        }
    }
}
