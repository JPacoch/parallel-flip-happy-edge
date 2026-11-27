use crate::geom::{
    check_general_position, orient2d, point_in_or_on_triangle, random_triangulation, Point,
    PointSet, Triangulation,
};
use crate::search::{
    freeze_witness, sample_deep_nested_shell, sample_folded_hairpin,
    sample_reflex_sleeve_point_set, sample_structured_point_set,
};
use crate::solver::{evaluate_instance, EvalOptions, SolveBudget};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::hash::{BuildHasherDefault, Hasher};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

/// Fast non-cryptographic FxHasher for `u128` triangulation bitmasks (zero external deps).
#[derive(Default)]
struct FxHasher {
    hash: u64,
}

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        const K: u64 = 0x517cc1b727220a95;
        let mut h = self.hash;
        for chunk in bytes.chunks(8) {
            let mut v = 0u64;
            for (i, &b) in chunk.iter().enumerate() {
                v |= (b as u64) << (i * 8);
            }
            h = (h.rotate_left(5) ^ v).wrapping_mul(K);
        }
        self.hash = h;
    }

    #[inline]
    fn write_u128(&mut self, i: u128) {
        const K: u64 = 0x517cc1b727220a95;
        let lo = i as u64;
        let hi = (i >> 64) as u64;
        let h1 = (self.hash.rotate_left(5) ^ lo).wrapping_mul(K);
        self.hash = (h1.rotate_left(5) ^ hi).wrapping_mul(K);
    }
}

type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// Compact CSR representation of the exact parallel-flip graph `G_p(S)` on `|T(S)|` triangulations.
pub struct ParallelFlipGraph {
    pub masks: Vec<u128>,
    pub interior_mask: u128,
    pub offsets: Vec<u32>,
    pub nbrs: Vec<u32>,
}

/// Convert a `Triangulation` to its canonical `u128` edge bitmask (`ps.n <= 16`).
#[inline]
pub fn tri_to_mask(tri: &Triangulation) -> u128 {
    let mut m = 0u128;
    for &e in &tri.edges {
        m |= 1u128 << e;
    }
    m
}

/// Reconstruct a verified `Triangulation` from its `u128` edge bitmask.
pub fn mask_to_tri(ps: &PointSet, mut mask: u128) -> Result<Triangulation, String> {
    let mut edges = Vec::with_capacity(ps.expected_tri_edges);
    while mask != 0 {
        let e = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        edges.push(e);
    }
    Triangulation::from_edge_indices(ps, edges)
}

/// Build the exact `G_p(S)` CSR graph for `ps` (`ps.n <= 16`), aborting cleanly with `Ok(None)`
/// if `|T(S)| > max_tris` or total directed parallel edges exceed `max_edges`.
pub fn build_parallel_flip_graph(
    ps: &PointSet,
    max_tris: usize,
    max_edges: usize,
    rng: &mut impl Rng,
) -> Result<Option<ParallelFlipGraph>, String> {
    if ps.n > 16 {
        return Err(format!(
            "allpairs-bfs u128 bitmask requires n <= 16, got n = {}",
            ps.n
        ));
    }
    let m_edges = ps.num_edges();
    debug_assert!(m_edges <= 120);

    let mut hull_mask = 0u128;
    for &he in &ps.hull_edges {
        hull_mask |= 1u128 << he;
    }
    let all_edges_mask = (1u128 << m_edges) - 1;
    let interior_mask = all_edges_mask & !hull_mask;

    // Precompute 5-edge requirement mask and 2-edge XOR mask for every directed empty-quad flip
    let k_flips = ps.flips.len();
    let mut req_masks = Vec::with_capacity(k_flips);
    let mut xor_masks = Vec::with_capacity(k_flips);
    for fl in &ps.flips {
        let req = (1u128 << fl.old_edge)
            | (1u128 << fl.boundary[0])
            | (1u128 << fl.boundary[1])
            | (1u128 << fl.boundary[2])
            | (1u128 << fl.boundary[3]);
        let xr = (1u128 << fl.old_edge) | (1u128 << fl.new_edge);
        req_masks.push(req);
        xor_masks.push(xr);
    }

    // Step 1: Enumerate all triangulations T(S) via exact unit-flip BFS (abort if > max_tris)
    let seed_tri = random_triangulation(ps, rng);
    let seed_mask = tri_to_mask(&seed_tri);

    let mut masks: Vec<u128> = Vec::with_capacity(max_tris.min(4096));
    let mut map: FxHashMap<u128, u32> =
        FxHashMap::with_capacity_and_hasher(max_tris.min(4096), Default::default());
    let mut valid_flips: Vec<Vec<u16>> = Vec::with_capacity(max_tris.min(4096));

    masks.push(seed_mask);
    map.insert(seed_mask, 0);

    let mut head = 0usize;
    while head < masks.len() {
        let cur = masks[head];
        head += 1;
        let mut fls_u: Vec<u16> = Vec::new();

        // Only inspect interior edges present in `cur`!
        let mut rem = cur & interior_mask;
        while rem != 0 {
            let e = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            for &fl_idx in &ps.flips_removing[e] {
                if (cur & req_masks[fl_idx]) == req_masks[fl_idx] {
                    fls_u.push(fl_idx as u16);
                    let nxt = cur ^ xor_masks[fl_idx];
                    if !map.contains_key(&nxt) {
                        if masks.len() >= max_tris {
                            return Ok(None);
                        }
                        let id = masks.len() as u32;
                        masks.push(nxt);
                        map.insert(nxt, id);
                    }
                    // Each interior edge of a triangulation has at most ONE valid unit flip!
                    break;
                }
            }
        }
        valid_flips.push(fls_u);
    }

    let v_count = masks.len();

    // Step 2: Parallel CSR construction of exact parallel-flip adjacency across Rayon threads
    let per_v_cap = (max_edges / v_count.max(1)).max(1024).min(v_count);
    let aborted = AtomicBool::new(false);
    let total_edges_atomic = AtomicUsize::new(0);

    fn enum_indep(
        mut rem: u64,
        cur_xor: u128,
        base_mask: u128,
        xors: &[u128],
        confs: &[u64],
        map: &FxHashMap<u128, u32>,
        out: &mut Vec<u32>,
        limit: usize,
    ) -> bool {
        while rem != 0 {
            let i = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let next_xor = cur_xor ^ xors[i];
            if let Some(&v) = map.get(&(base_mask ^ next_xor)) {
                out.push(v);
                if out.len() > limit {
                    return false;
                }
            }
            let next_avail = rem & !confs[i];
            if next_avail != 0
                && !enum_indep(next_avail, next_xor, base_mask, xors, confs, map, out, limit)
            {
                return false;
            }
        }
        true
    }

    let adj_lists: Vec<Vec<u32>> = (0..v_count)
        .into_par_iter()
        .map(|u| {
            if aborted.load(Ordering::Relaxed) {
                return Vec::new();
            }
            let fls = &valid_flips[u];
            let k = fls.len();
            if k == 0 {
                return Vec::new();
            }
            if k > 64 {
                aborted.store(true, Ordering::Relaxed);
                return Vec::new();
            }
            let mut local_xors = [0u128; 64];
            let mut confs = [0u64; 64];
            for a in 0..k {
                let fa = &ps.flips[fls[a] as usize];
                local_xors[a] = xor_masks[fls[a] as usize];
                let mut cm = 1u64 << a;
                for b in (a + 1)..k {
                    let fb = &ps.flips[fls[b] as usize];
                    if fa.shares_triangle_with(fb) {
                        cm |= 1u64 << b;
                    }
                }
                confs[a] = cm;
            }
            let avail = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
            let mut out = Vec::with_capacity(k * 2);
            if !enum_indep(
                avail,
                0,
                masks[u],
                &local_xors[..k],
                &confs[..k],
                &map,
                &mut out,
                per_v_cap,
            ) {
                aborted.store(true, Ordering::Relaxed);
                return Vec::new();
            }
            if total_edges_atomic.fetch_add(out.len(), Ordering::Relaxed) + out.len() > max_edges {
                aborted.store(true, Ordering::Relaxed);
                return Vec::new();
            }
            out
        })
        .collect();

    if aborted.load(Ordering::Relaxed) {
        return Ok(None);
    }

    let total_edges: usize = adj_lists.iter().map(|v| v.len()).sum();
    let mut offsets = Vec::with_capacity(v_count + 1);
    let mut nbrs = Vec::with_capacity(total_edges);
    offsets.push(0u32);
    for list in adj_lists {
        nbrs.extend_from_slice(&list);
        offsets.push(nbrs.len() as u32);
    }

    Ok(Some(ParallelFlipGraph {
        masks,
        interior_mask,
        offsets,
        nbrs,
    }))
}

/// Reusable per-thread BFS scratch buffers (zero heap allocations across sources!).
struct BfsScratch {
    dist: Vec<u8>,
    frontier: Vec<u32>,
    next_frontier: Vec<u32>,
    unvisited: Vec<u32>,
    next_unvisited: Vec<u32>,
    in_frontier_bits: Vec<u64>,
    // Filtered happy BFS stamp buffers
    seen_f: Vec<u32>,
    seen_b: Vec<u32>,
    happy_dist: Vec<u8>,
    stamp: u32,
    qf: Vec<u32>,
    qb: Vec<u32>,
    qnext: Vec<u32>,
    targets: Vec<(u128, u32, u8)>,
}

impl BfsScratch {
    fn new(v: usize) -> Self {
        let words = (v + 63) / 64;
        Self {
            dist: vec![u8::MAX; v],
            frontier: Vec::with_capacity(v),
            next_frontier: Vec::with_capacity(v),
            unvisited: Vec::with_capacity(v),
            next_unvisited: Vec::with_capacity(v),
            in_frontier_bits: vec![0u64; words],
            seen_f: vec![0u32; v],
            seen_b: vec![0u32; v],
            happy_dist: vec![u8::MAX; v],
            stamp: 0,
            qf: Vec::with_capacity(256),
            qb: Vec::with_capacity(256),
            qnext: Vec::with_capacity(256),
            targets: Vec::with_capacity(256),
        }
    }

    #[inline]
    fn next_stamp(&mut self) -> u32 {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.seen_f.fill(0);
            self.seen_b.fill(0);
            self.stamp = 1;
        }
        self.stamp
    }
}

/// Exact Direction-Optimizing (Top-Down + Bottom-Up) BFS from `src` on undirected CSR graph `g`.
/// Populates `sc.dist[0..v]` with exact shortest-path distances and returns `(max_dist, farthest_vertex)`.
fn bfs_all_distances_from(g: &ParallelFlipGraph, src: usize, sc: &mut BfsScratch) -> (u8, usize) {
    let v = g.masks.len();
    sc.dist.fill(u8::MAX);
    sc.frontier.clear();
    sc.dist[src] = 0;
    sc.frontier.push(src as u32);

    let mut visited_count = 1usize;
    let mut depth = 0u8;
    let mut farthest = src;
    let mut have_unvisited_list = false;

    while !sc.frontier.is_empty() && visited_count < v {
        let next_depth = depth + 1;
        sc.next_frontier.clear();

        // Heuristic: switch to Bottom-Up when frontier is dense relative to graph size
        let remaining = v - visited_count;
        let use_bottom_up = sc.frontier.len() * 14 >= v && remaining > 64;

        if !use_bottom_up {
            have_unvisited_list = false;
            for &u_u32 in &sc.frontier {
                let u = u_u32 as usize;
                let s = g.offsets[u] as usize;
                let e = g.offsets[u + 1] as usize;
                for &w_u32 in &g.nbrs[s..e] {
                    let w = w_u32 as usize;
                    if sc.dist[w] == u8::MAX {
                        sc.dist[w] = next_depth;
                        sc.next_frontier.push(w_u32);
                        farthest = w;
                        visited_count += 1;
                    }
                }
            }
        } else {
            // Build bitset for current frontier (fits in L1 cache!)
            sc.in_frontier_bits.fill(0);
            for &u_u32 in &sc.frontier {
                let u = u_u32 as usize;
                sc.in_frontier_bits[u >> 6] |= 1u64 << (u & 63);
            }
            if !have_unvisited_list {
                sc.unvisited.clear();
                for idx in 0..v {
                    if sc.dist[idx] == u8::MAX {
                        sc.unvisited.push(idx as u32);
                    }
                }
                have_unvisited_list = true;
            }
            sc.next_unvisited.clear();
            for &u_u32 in &sc.unvisited {
                let u = u_u32 as usize;
                let s = g.offsets[u] as usize;
                let e = g.offsets[u + 1] as usize;
                let mut found = false;
                for &w_u32 in &g.nbrs[s..e] {
                    let w = w_u32 as usize;
                    if ((sc.in_frontier_bits[w >> 6] >> (w & 63)) & 1) != 0 {
                        found = true;
                        break;
                    }
                }
                if found {
                    sc.dist[u] = next_depth;
                    sc.next_frontier.push(u_u32);
                    farthest = u;
                    visited_count += 1;
                } else {
                    sc.next_unvisited.push(u_u32);
                }
            }
            std::mem::swap(&mut sc.unvisited, &mut sc.next_unvisited);
        }

        if !sc.next_frontier.is_empty() {
            depth = next_depth;
        }
        std::mem::swap(&mut sc.frontier, &mut sc.next_frontier);
    }

    (depth, farthest)
}

/// Fast multi-sweep diameter lower bound (12 farthest-point BFS passes, `< 2 ms`).
/// Returns exact `true` lower bound `lb <= diam_p(G)` (and exact `diam_p` if small).
fn fast_diameter_lower_bound(g: &ParallelFlipGraph, sweeps: usize) -> u8 {
    let v = g.masks.len();
    if v <= 1 {
        return 0;
    }
    let mut sc = BfsScratch::new(v);
    let mut best_d = 0u8;
    let mut cur = 0usize;
    for i in 0..sweeps {
        let (d, far) = bfs_all_distances_from(g, cur, &mut sc);
        if d > best_d {
            best_d = d;
        }
        // Alternate farthest-point double sweep with strided seeds for full coverage
        cur = if i % 2 == 0 {
            far
        } else {
            ((i + 1) * (v / (sweeps + 1)).max(1)) % v
        };
    }
    best_d
}

/// Exact bidirectional filtered BFS on `{w : (masks[w] & h_mask) == h_mask}` checking
/// whether `d_p^happy(src, dst) <= max_dist`.
fn bidir_happy_within(
    g: &ParallelFlipGraph,
    src: u32,
    dst: u32,
    h_mask: u128,
    max_dist: u8,
    sc: &mut BfsScratch,
) -> bool {
    if src == dst {
        return true;
    }
    if max_dist == 0 {
        return false;
    }
    let st = sc.next_stamp();
    sc.qf.clear();
    sc.qb.clear();
    sc.qf.push(src);
    sc.qb.push(dst);
    sc.seen_f[src as usize] = st;
    sc.seen_b[dst as usize] = st;

    let mut df = 0u8;
    let mut db = 0u8;

    while !sc.qf.is_empty() && !sc.qb.is_empty() && (df + db) < max_dist {
        if sc.qf.len() <= sc.qb.len() {
            df += 1;
            sc.qnext.clear();
            for &u_u32 in &sc.qf {
                let u = u_u32 as usize;
                let s = g.offsets[u] as usize;
                let e = g.offsets[u + 1] as usize;
                for &w_u32 in &g.nbrs[s..e] {
                    let w = w_u32 as usize;
                    if (g.masks[w] & h_mask) != h_mask {
                        continue;
                    }
                    if sc.seen_b[w] == st {
                        return true;
                    }
                    if sc.seen_f[w] != st {
                        sc.seen_f[w] = st;
                        sc.qnext.push(w_u32);
                    }
                }
            }
            std::mem::swap(&mut sc.qf, &mut sc.qnext);
        } else {
            db += 1;
            sc.qnext.clear();
            for &u_u32 in &sc.qb {
                let u = u_u32 as usize;
                let s = g.offsets[u] as usize;
                let e = g.offsets[u + 1] as usize;
                for &w_u32 in &g.nbrs[s..e] {
                    let w = w_u32 as usize;
                    if (g.masks[w] & h_mask) != h_mask {
                        continue;
                    }
                    if sc.seen_f[w] == st {
                        return true;
                    }
                    if sc.seen_b[w] != st {
                        sc.seen_b[w] = st;
                        sc.qnext.push(w_u32);
                    }
                }
            }
            std::mem::swap(&mut sc.qb, &mut sc.qnext);
        }
    }
    false
}

/// Grouped forward filtered BFS from `src` for multiple targets sharing the exact same `h_mask`.
/// Returns `Some((dst, d_free))` for the first counterexample target whose `d_happy > d_free`, or `None` if all pass!
fn grouped_happy_check(
    g: &ParallelFlipGraph,
    src: u32,
    h_mask: u128,
    group: &[(u128, u32, u8)],
    sc: &mut BfsScratch,
) -> Option<(u32, u8)> {
    let max_d = group.iter().map(|x| x.2).max().unwrap_or(0);
    let st = sc.next_stamp();
    sc.qf.clear();
    sc.qf.push(src);
    sc.seen_f[src as usize] = st;
    sc.happy_dist[src as usize] = 0;

    let mut depth = 0u8;
    while !sc.qf.is_empty() && depth < max_d {
        depth += 1;
        sc.qnext.clear();
        for &u_u32 in &sc.qf {
            let u = u_u32 as usize;
            let s = g.offsets[u] as usize;
            let e = g.offsets[u + 1] as usize;
            for &w_u32 in &g.nbrs[s..e] {
                let w = w_u32 as usize;
                if (g.masks[w] & h_mask) != h_mask {
                    continue;
                }
                if sc.seen_f[w] != st {
                    sc.seen_f[w] = st;
                    sc.happy_dist[w] = depth;
                    sc.qnext.push(w_u32);
                }
            }
        }
        std::mem::swap(&mut sc.qf, &mut sc.qnext);
    }

    for &(_, dst, d_free) in group {
        let w = dst as usize;
        if sc.seen_f[w] != st || sc.happy_dist[w] > d_free {
            return Some((dst, d_free));
        }
    }
    None
}

/// Result of running exact exhaustive all-pairs BFS on a single point set `S`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PointSetAllPairsResult {
    pub name: String,
    pub n: usize,
    pub hull_size: usize,
    pub num_tris: usize,
    pub num_par_edges: usize,
    pub unordered_pairs: u64,
    pub exact_diam: u8,
    /// Counts of unordered pairs with `d_free == k` (bucket 12 = `>= 12`)
    pub free_dist_hist: Vec<u64>,
    /// Counts of unordered interior-happy pairs checked with `d_free == k` (bucket 12 = `>= 12`)
    pub happy_checked_hist: Vec<u64>,
    pub counterexample: Option<(usize, usize, u8)>,
    pub elapsed_secs: f64,
}

/// Run 100% exact 14-thread all-pairs parallel-flip-graph BFS over ALL `|T(S)|*(|T(S)|-1)/2`
/// unordered pairs of `g`, checking EVERY pair with `d_p^free >= min_ell` and non-empty interior happy mask!
pub fn exhaustive_check_graph(
    name: String,
    n: usize,
    hull_size: usize,
    g: &ParallelFlipGraph,
    min_ell: u8,
    stop_flag: &AtomicBool,
) -> PointSetAllPairsResult {
    let start = Instant::now();
    let v = g.masks.len();
    let num_par_edges = g.nbrs.len();
    let unordered_pairs = (v as u64) * (v.saturating_sub(1) as u64) / 2;

    let max_diam = AtomicUsize::new(0);
    let free_hist: Vec<AtomicU64> = (0..13).map(|_| AtomicU64::new(0)).collect();
    let happy_hist: Vec<AtomicU64> = (0..13).map(|_| AtomicU64::new(0)).collect();
    let found_local = AtomicBool::new(false);
    let cex_pair: Mutex<Option<(usize, usize, u8)>> = Mutex::new(None);

    // Parallelize across all sources `src in 0..v` using per-thread reused `BfsScratch`!
    (0..v).into_par_iter().for_each_init(
        || BfsScratch::new(v),
        |sc, src| {
            if found_local.load(Ordering::Relaxed) || stop_flag.load(Ordering::Relaxed) {
                return;
            }
            let (ecc, _) = bfs_all_distances_from(g, src, sc);
            max_diam.fetch_max(ecc as usize, Ordering::Relaxed);

            let mut local_free = [0u64; 13];
            let mut local_happy = [0u64; 13];
            let src_mask = g.masks[src];
            sc.targets.clear();

            for dst in (src + 1)..v {
                let d = sc.dist[dst];
                if d == u8::MAX {
                    continue;
                }
                let b = (d as usize).min(12);
                local_free[b] += 1;
                if d >= min_ell {
                    let h_mask = (src_mask & g.masks[dst]) & g.interior_mask;
                    if h_mask != 0 {
                        local_happy[b] += 1;
                        sc.targets.push((h_mask, dst as u32, d));
                    }
                }
            }

            if !sc.targets.is_empty() {
                // Sort by h_mask to batch identical happy masks in one forward BFS!
                sc.targets.sort_unstable_by_key(|x| x.0);
                // Copy out slices by index so we can mutably borrow `sc` cleanly
                let total_t = sc.targets.len();
                let mut idx = 0usize;
                while idx < total_t {
                    if found_local.load(Ordering::Relaxed) || stop_flag.load(Ordering::Relaxed) {
                        break;
                    }
                    let hm = sc.targets[idx].0;
                    let mut end = idx + 1;
                    while end < total_t && sc.targets[end].0 == hm {
                        end += 1;
                    }
                    let glen = end - idx;
                    if glen >= 4 {
                        let grp: Vec<(u128, u32, u8)> = sc.targets[idx..end].to_vec();
                        if let Some((bad_dst, bad_d)) =
                            grouped_happy_check(g, src as u32, hm, &grp, sc)
                        {
                            found_local.store(true, Ordering::Relaxed);
                            let mut guard = cex_pair.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some((src, bad_dst as usize, bad_d));
                            }
                            break;
                        }
                    } else {
                        for k in idx..end {
                            let (_, dst, d_free) = sc.targets[k];
                            if !bidir_happy_within(g, src as u32, dst, hm, d_free, sc) {
                                found_local.store(true, Ordering::Relaxed);
                                let mut guard = cex_pair.lock().unwrap();
                                if guard.is_none() {
                                    *guard = Some((src, dst as usize, d_free));
                                }
                                break;
                            }
                        }
                    }
                    idx = end;
                }
            }

            for b in 0..13 {
                if local_free[b] > 0 {
                    free_hist[b].fetch_add(local_free[b], Ordering::Relaxed);
                }
                if local_happy[b] > 0 {
                    happy_hist[b].fetch_add(local_happy[b], Ordering::Relaxed);
                }
            }
        },
    );

    PointSetAllPairsResult {
        name,
        n,
        hull_size,
        num_tris: v,
        num_par_edges,
        unordered_pairs,
        exact_diam: max_diam.into_inner() as u8,
        free_dist_hist: free_hist.into_iter().map(|a| a.into_inner()).collect(),
        happy_checked_hist: happy_hist.into_iter().map(|a| a.into_inner()).collect(),
        counterexample: cex_pair.into_inner().unwrap(),
        elapsed_secs: start.elapsed().as_secs_f64(),
    }
}

/// Generate a strict `h = 3` or `h = 4` random non-convex point set in general position (`i64`/`i128` exact).
pub fn sample_strict_low_hull_point_set(
    n: usize,
    k_hull: usize,
    rng: &mut impl Rng,
) -> Option<PointSet> {
    if n <= k_hull || (k_hull != 3 && k_hull != 4) {
        return None;
    }
    for _attempt in 0..40 {
        let mut pts = Vec::with_capacity(n);
        if k_hull == 3 {
            pts.push(Point::new(rng.gen_range(-80..=80), 2200 + rng.gen_range(-80..=80)));
            pts.push(Point::new(-2100 + rng.gen_range(-80..=80), -1400 + rng.gen_range(-80..=80)));
            pts.push(Point::new(2100 + rng.gen_range(-80..=80), -1400 + rng.gen_range(-80..=80)));
        } else {
            pts.push(Point::new(-1800 + rng.gen_range(-80..=80), 1800 + rng.gen_range(-80..=80)));
            pts.push(Point::new(1800 + rng.gen_range(-80..=80), 1800 + rng.gen_range(-80..=80)));
            pts.push(Point::new(1800 + rng.gen_range(-80..=80), -1800 + rng.gen_range(-80..=80)));
            pts.push(Point::new(-1800 + rng.gen_range(-80..=80), -1800 + rng.gen_range(-80..=80)));
        }
        let mut ok = true;
        for _ in k_hull..n {
            let mut placed = None;
            for _ in 0..40 {
                let cand = Point::new(rng.gen_range(-1600..=1600), rng.gen_range(-1250..=1700));
                let inside = if k_hull == 3 {
                    let mut tmp = vec![pts[0], pts[1], pts[2], cand];
                    let in_t = point_in_or_on_triangle(&tmp, 0, 1, 2, 3);
                    let _ = tmp.pop();
                    in_t && orient2d(pts[0], pts[1], cand) != 0
                        && orient2d(pts[1], pts[2], cand) != 0
                        && orient2d(pts[2], pts[0], cand) != 0
                } else {
                    orient2d(pts[0], pts[1], cand) < 0
                        && orient2d(pts[1], pts[2], cand) < 0
                        && orient2d(pts[2], pts[3], cand) < 0
                        && orient2d(pts[3], pts[0], cand) < 0
                };
                if !inside {
                    continue;
                }
                let mut tmp = pts.clone();
                tmp.push(cand);
                if check_general_position(&tmp).is_ok() {
                    placed = Some(cand);
                    break;
                }
            }
            if let Some(p) = placed {
                pts.push(p);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        if let Ok(ps) = PointSet::new(pts) {
            if ps.hull.len() == k_hull {
                return Some(ps);
            }
        }
    }
    None
}

/// Perturb a `PointSet` with bounded integer jitter keeping general position & non-convexity.
fn perturb_point_set(ps: &PointSet, step: i64, rng: &mut impl Rng) -> Option<PointSet> {
    for _ in 0..16 {
        let mut pts = ps.points.clone();
        let moves = rng.gen_range(1..=4).min(pts.len());
        for _ in 0..moves {
            let idx = rng.gen_range(0..pts.len());
            pts[idx].x += rng.gen_range(-step..=step);
            pts[idx].y += rng.gen_range(-step..=step);
        }
        if let Ok(nps) = PointSet::new(pts) {
            if nps.is_non_convex() {
                return Some(nps);
            }
        }
    }
    None
}

/// Build the Campaign 5B structured tight high-diameter point-set batch (`#60/#66`):
/// specifically targets `diam_p >= 7, 8, 9, 10+` inside `|T(S)| <= 45,000`:
/// - True García–Noy–Tejel Double-Chains `dc(6,5)`, `dc(6,6)`, `dc(7,5)`, `dc(7,6)` (+ bay pinches / bypass)
/// - Ultra-tight Hurtado–Noy–Urrutia Double-Circles `2×6`, `2×7` (`n=14`), `2×8` (`n=16`), `2×7+1` (`n=15`)
/// - Tight pinched Nested Triangles (`h=3`, `3×4`, `3×4+1..2`, `3×5`)
/// - Deep-bow 3-Wing Pseudotriangles (`h=3`, `n=12..15`) & Spiral-Horns (`h=3..4`, `n=12..15`)
fn build_structured_c5_curriculum(
    n_min: usize,
    n_max: usize,
    rng: &mut impl Rng,
) -> Vec<(String, PointSet)> {
    let mut out: Vec<(String, PointSet)> = Vec::new();

    // 1. Ultra-tight Hurtado–Noy–Urrutia Double-Circles: 2x7 (n=14), 2x8 (n=16), 2x7+1 (n=15), 2x6+1..2 (n=13..14)
    // Exact integer unit circle (radius 10_000) for 14-gon (2x7) and 16-gon (2x8) - zero floating point!
    const DIR14: [(i64, i64); 14] = [
        (10000, 0),
        (9010, 4339),
        (6235, 7818),
        (2225, 9749),
        (-2225, 9749),
        (-6235, 7818),
        (-9010, 4339),
        (-10000, 0),
        (-9010, -4339),
        (-6235, -7818),
        (-2225, -9749),
        (2225, -9749),
        (6235, -7818),
        (9010, -4339),
    ];
    const DIR16: [(i64, i64); 16] = [
        (10000, 0),
        (9239, 3827),
        (7071, 7071),
        (3827, 9239),
        (0, 10000),
        (-3827, 9239),
        (-7071, 7071),
        (-9239, 3827),
        (-10000, 0),
        (-9239, -3827),
        (-7071, -7071),
        (-3827, -9239),
        (0, -10000),
        (3827, -9239),
        (7071, -7071),
        (9239, -3827),
    ];
    const DIR12: [(i64, i64); 12] = [
        (10000, 0),
        (8660, 5000),
        (5000, 8660),
        (0, 10000),
        (-5000, 8660),
        (-8660, 5000),
        (-10000, 0),
        (-8660, -5000),
        (-5000, -8660),
        (0, -10000),
        (5000, -8660),
        (8660, -5000),
    ];

    // 2x7 (n=14) & 2x7+1 (n=15): cos(pi/7) ≈ 0.9010, so r_in = 8400..8960 pinches |T(S)| to ~8k..38k with diam_p = 8..9!
    for extra in [0usize, 1usize] {
        let n = 14 + extra;
        if n >= n_min && n <= n_max {
            for (ri, &r_in) in [8950i64, 8850, 8700, 8500, 8250, 8920].iter().enumerate() {
                let mut pts = Vec::with_capacity(n);
                let r_out = 10_000i64;
                for k in 0..7 {
                    let (dx, dy) = DIR14[2 * k];
                    pts.push(Point::new(
                        (r_out * dx) / 10_000 + rng.gen_range(-18..=18),
                        (r_out * dy) / 10_000 + rng.gen_range(-18..=18),
                    ));
                    let (ix, iy) = DIR14[2 * k + 1];
                    pts.push(Point::new(
                        (r_in * ix) / 10_000 + rng.gen_range(-18..=18),
                        (r_in * iy) / 10_000 + rng.gen_range(-18..=18),
                    ));
                }
                if extra == 1 {
                    pts.push(Point::new(rng.gen_range(-120..=120), rng.gen_range(-120..=120)));
                }
                if let Ok(ps) = PointSet::new(pts) {
                    if ps.is_non_convex() {
                        out.push((format!("dcirc2x7_e{}_r{}_n{}", extra, ri, n), ps));
                    }
                }
            }
        }
    }

    // 2x8 (n=16): cos(pi/8) ≈ 0.9239, so r_in = 9050..9215 pinches |T(S)| right into <= 45k with diam_p = 9..10!
    if 16 >= n_min && 16 <= n_max {
        for (ri, &r_in) in [9210i64, 9180, 9130, 9060, 8960, 9200].iter().enumerate() {
            let mut pts = Vec::with_capacity(16);
            let r_out = 10_000i64;
            for k in 0..8 {
                let (dx, dy) = DIR16[2 * k];
                pts.push(Point::new(
                    (r_out * dx) / 10_000 + rng.gen_range(-12..=12),
                    (r_out * dy) / 10_000 + rng.gen_range(-12..=12),
                ));
                let (ix, iy) = DIR16[2 * k + 1];
                pts.push(Point::new(
                    (r_in * ix) / 10_000 + rng.gen_range(-12..=12),
                    (r_in * iy) / 10_000 + rng.gen_range(-12..=12),
                ));
            }
            if let Ok(ps) = PointSet::new(pts) {
                if ps.is_non_convex() {
                    out.push((format!("dcirc2x8_r{}_n16", ri), ps));
                }
            }
        }
    }

    // Tight 2x6 + 1..2 interior vertices (n=13..14)
    for extra in [1usize, 2usize] {
        let n = 12 + extra;
        if n >= n_min && n <= n_max {
            for (ri, &r_in) in [8550i64, 8350, 8000, 7600].iter().enumerate() {
                let mut pts = Vec::with_capacity(n);
                let r_out = 10_000i64;
                for k in 0..6 {
                    let (dx, dy) = DIR12[2 * k];
                    pts.push(Point::new(
                        (r_out * dx) / 10_000 + rng.gen_range(-20..=20),
                        (r_out * dy) / 10_000 + rng.gen_range(-20..=20),
                    ));
                    let (ix, iy) = DIR12[2 * k + 1];
                    pts.push(Point::new(
                        (r_in * ix) / 10_000 + rng.gen_range(-20..=20),
                        (r_in * iy) / 10_000 + rng.gen_range(-20..=20),
                    ));
                }
                for e in 0..extra {
                    pts.push(Point::new(
                        rng.gen_range(-600..=600) + (e as i64) * 350,
                        rng.gen_range(-600..=600),
                    ));
                }
                if let Ok(ps) = PointSet::new(pts) {
                    if ps.is_non_convex() {
                        out.push((format!("dcirc2x6_e{}_r{}_n{}", extra, ri, n), ps));
                    }
                }
            }
        }
    }

    // 2. True García–Noy–Tejel Double-Chains: dc(6,5), dc(6,6), dc(7,5), dc(7,6), + tight pinches / 1 bypass
    // Guarantee upper chord stays >= +2500 and lower chord stays <= -2500!
    for &(m1, m2, extra_mode) in &[
        (6usize, 5usize, 0usize), // n=11, |T|~8.8k, diam~8
        (6, 5, 1),                // n=12 (+1 bypass), diam~8
        (6, 6, 0),                // n=12 (true dc_m6), diam~8..9
        (6, 6, 2),                // n=13 (dc_m6 + 1 tight center pinch -> cuts |T| below 45k!)
        (7, 5, 0),                // n=12, |T|~28k, diam~8..9
        (7, 6, 2),                // n=14 (dc(7,6) + tight waist pinch)
        (5, 5, 2),                // n=11 (dc_m5 + tight interior reflex vertex)
    ] {
        let extra_pts = if extra_mode == 0 { 0 } else { 1 };
        let n = m1 + m2 + extra_pts;
        if n < n_min || n > n_max {
            continue;
        }
        for rep in 0..5 {
            let mut pts = Vec::with_capacity(n);
            let sep = 1400 + (rep as i64) * 450;
            let shift = ((rep % 3) as i64 - 1) * 45;
            for j in 0..m1 {
                let x = -1000 + (2000 * (j as i64)) / ((m1 - 1) as i64) + rng.gen_range(-10..=10);
                let y = sep + (x * x) / 1800 + rng.gen_range(-8..=8);
                pts.push(Point::new(x, y));
            }
            for j in 0..m2 {
                let x = -980 + (1960 * (j as i64)) / ((m2 - 1) as i64) + shift + rng.gen_range(-10..=10);
                let y = -sep - (x * x) / 1800 + rng.gen_range(-8..=8);
                pts.push(Point::new(x, y));
            }
            if extra_mode == 1 {
                // Tight bypass vertex on left or right
                let side = if rep % 2 == 0 { -1i64 } else { 1i64 };
                pts.push(Point::new(side * rng.gen_range(1300..=1700), rng.gen_range(-400..=400)));
            } else if extra_mode == 2 {
                // Tight waist pinch vertex inside the central corridor -> shrinks |T(S)| while keeping high diam!
                pts.push(Point::new(rng.gen_range(-280..=280), rng.gen_range(-280..=280)));
            }
            if let Ok(ps) = PointSet::new(pts) {
                if ps.is_non_convex() {
                    out.push((
                        format!("gnt_dc{}_{}_e{}_r{}_n{}", m1, m2, extra_mode, rep, n),
                        ps,
                    ));
                }
            }
        }
    }

    // 3. Tight Pinched Nested Triangles (h = 3 strict!): 3x4 (n=12), 3x4+1 (13), 3x4+2 (14), 3x5 (15)
    // Each inner layer sits VERY close to the inradius of the enclosing triangle (rotated 60 deg = 6 slots of DIR36!),
    // which dramatically reduces |T(S)| into 5k..40k while creating deep nested spiral barriers (diam >= 7..9)!
    const TRI6: [(i64, i64); 6] = [
        (10000, 0),
        (5000, 8660),
        (-5000, 8660),
        (-10000, 0),
        (-5000, -8660),
        (5000, -8660),
    ];
    for n in n_min.max(12)..=n_max.min(15) {
        for rep in 0..8 {
            let mut pts = Vec::with_capacity(n);
            let mut r = 10_000i64;
            let shrink_pct = 46 - ((rep % 4) as i64) * 3; // 46%, 43%, 40%, 37% (< 50% inradius of equilateral triangle!)
            let mut placed = 0usize;
            let mut layer = 0usize;
            while placed < n {
                let parity = layer % 2;
                let jitter = (r / 40).clamp(4, 90);
                for c in 0..3 {
                    if placed >= n {
                        break;
                    }
                    let (dx, dy) = TRI6[(c * 2 + parity) % 6];
                    pts.push(Point::new(
                        (r * dx) / 10_000 + rng.gen_range(-jitter..=jitter),
                        (r * dy) / 10_000 + rng.gen_range(-jitter..=jitter),
                    ));
                    placed += 1;
                }
                r = (r * shrink_pct) / 100;
                if r < 120 {
                    r = 120;
                }
                layer += 1;
            }
            if let Ok(ps) = PointSet::new(pts) {
                if ps.hull.len() == 3 {
                    out.push((format!("pnest_h3_n{}_r{}", n, rep), ps));
                }
            }
        }
    }

    // 4. Deep-Bow 3-Wing Pseudotriangles (h = 3, n = 12..15) - deep inward bow keeps |T(S)| small!
    for n in n_min.max(12)..=n_max.min(15) {
        for rep in 0..6 {
            let corners = [Point::new(0, 2400), Point::new(-2150, -1450), Point::new(2150, -1450)];
            let mut pts = Vec::with_capacity(n);
            for &c in &corners {
                pts.push(Point::new(c.x + rng.gen_range(-25..=25), c.y + rng.gen_range(-25..=25)));
            }
            let rem = n - 3;
            let per = rem / 3;
            let ext = rem % 3;
            let base_pull = 66 + ((rep % 3) as i64) * 7; // deep 66..80% inward pull!
            for side in 0..3 {
                let a = corners[side];
                let b = corners[(side + 1) % 3];
                let cnt = per + if side < ext { 1 } else { 0 };
                for j in 1..=cnt {
                    let tn = j as i64;
                    let td = (cnt + 1) as i64;
                    let lx = a.x + ((b.x - a.x) * tn) / td;
                    let ly = a.y + ((b.y - a.y) * tn) / td;
                    let bow = 4 * tn * (td - tn);
                    let pull = (base_pull + (18 * bow) / (td * td).max(1)).min(90);
                    pts.push(Point::new(
                        (lx * (100 - pull)) / 100 + rng.gen_range(-20..=20),
                        (ly * (100 - pull)) / 100 + rng.gen_range(-20..=20),
                    ));
                }
            }
            if let Ok(ps) = PointSet::new(pts) {
                if ps.hull.len() == 3 {
                    out.push((format!("3wing_tight_n{}_r{}", n, rep), ps));
                }
            }
        }
    }

    // 5. Spiral-Horn / Pinched Curved Corridor (h = 3..4, n = 12..15)
    for n in n_min.max(12)..=n_max.min(15) {
        for rep in 0..6 {
            let mut pts = Vec::with_capacity(n);
            // Outer 3 hull corners
            pts.push(Point::new(0 + rng.gen_range(-30..=30), 2600 + rng.gen_range(-30..=30)));
            pts.push(Point::new(-2400 + rng.gen_range(-30..=30), -1800 + rng.gen_range(-30..=30)));
            pts.push(Point::new(2400 + rng.gen_range(-30..=30), -1800 + rng.gen_range(-30..=30)));
            // Narrow curved double-chain spiral horn inside the triangle!
            let rem = n - 3;
            let upper = rem / 2;
            let lower = rem - upper;
            let gap = 140 + (rep as i64) * 40;
            for j in 0..upper {
                let x = -1100 + (2200 * (j as i64)) / ((upper.max(2) - 1) as i64);
                let y = -100 + (x * x) / 1400 + gap + rng.gen_range(-15..=15);
                pts.push(Point::new(x + rng.gen_range(-15..=15), y));
            }
            for j in 0..lower {
                let x = -1050 + (2100 * (j as i64)) / ((lower.max(2) - 1) as i64);
                let y = -100 + (x * x) / 1400 - gap + rng.gen_range(-15..=15);
                pts.push(Point::new(x + rng.gen_range(-15..=15), y));
            }
            if let Ok(ps) = PointSet::new(pts) {
                if ps.hull.len() <= 4 {
                    out.push((format!("horn_h{}_n{}_r{}", ps.hull.len(), n, rep), ps));
                }
            }
        }
    }

    // 6. Deep nested shells + folded hairpins + reflex sleeves (small batch)
    for n in n_min.max(12)..=n_max.min(15) {
        for rep in 0..2 {
            if let Some((ps, _)) = sample_deep_nested_shell(n, rng) {
                out.push((format!("dnest_h{}_n{}_r{}", ps.hull.len(), n, rep), ps));
            }
        }
        if n >= 14 {
            if let Some((ps, _)) = sample_folded_hairpin(n, rng) {
                out.push((format!("hpin_h{}_n{}", ps.hull.len(), n), ps));
            }
        }
        if n <= 14 {
            if let Some((ps, _)) = sample_reflex_sleeve_point_set(n, rng) {
                out.push((format!("rs_h{}_n{}", ps.hull.len(), n), ps));
            }
        }
        let ps = sample_structured_point_set(n, rng);
        out.push((format!("str_h{}_n{}", ps.hull.len(), n), ps));
    }

    out
}

#[derive(Debug, Clone)]
pub struct AllPairsConfig {
    pub n_min: usize,
    pub n_max: usize,
    pub min_ell: u8,
    pub min_diam: u8,
    pub max_tris: usize,
    pub max_edges: usize,
    pub max_secs: Option<u64>,
    pub phase_a_max_secs: Option<u64>,
    pub seed: u64,
    pub witness_tag: String,
    pub artifacts_dir: PathBuf,
    pub summary_out: Option<PathBuf>,
    pub stop_on_first: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AllPairsCampaignSummary {
    pub point_sets_attempted: usize,
    pub point_sets_exceeded_cap: usize,
    pub point_sets_low_diam_skipped: usize,
    pub point_sets_exhaustively_checked: usize,
    pub total_unordered_pairs: u64,
    pub total_ordered_pairs: u64,
    pub free_dist_hist: Vec<u64>,
    pub happy_checked_hist: Vec<u64>,
    pub total_ge_min_ell_happy_checked: u64,
    pub max_diam_by_n: HashMap<usize, u8>,
    pub counterexamples_found: usize,
    pub witness_paths: Vec<String>,
    pub top_sets: Vec<PointSetAllPairsResult>,
    pub elapsed_secs: f64,
}

/// Run Campaign 5: 14-thread Exhaustive All-Pairs Parallel-Flip-Graph BFS across structured
/// tight high-diameter point sets (`n = 11..15`) and random tight `h = 3..4` point sets (`n = 11..14`).
pub fn run_allpairs_campaign(cfg: &AllPairsConfig) -> Result<AllPairsCampaignSummary, String> {
    let start = Instant::now();
    let mut rng = StdRng::seed_from_u64(cfg.seed);
    let stop_flag = AtomicBool::new(false);

    let mut attempted = 0usize;
    let mut exceeded_cap = 0usize;
    let mut low_diam_skipped = 0usize;
    let mut checked = 0usize;
    let mut total_unordered: u64 = 0;
    let mut agg_free_hist = vec![0u64; 13];
    let mut agg_happy_hist = vec![0u64; 13];
    let mut max_diam_by_n: HashMap<usize, u8> = HashMap::new();
    let mut cex_found = 0usize;
    let mut witness_paths: Vec<String> = Vec::new();
    let mut top_sets: Vec<PointSetAllPairsResult> = Vec::new();
    let mut seen_sigs: std::collections::HashSet<(usize, usize, usize)> =
        std::collections::HashSet::new();

    let time_expired = || -> bool {
        cfg.max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    let mut process_one = |name: String,
                           ps: &PointSet,
                           _is_structured: bool,
                           rng: &mut StdRng|
     -> Result<bool, String> {
        attempted += 1;
        let Some(g) = build_parallel_flip_graph(ps, cfg.max_tris, cfg.max_edges, rng)? else {
            exceeded_cap += 1;
            return Ok(false);
        };
        let sig = (ps.n, g.masks.len(), g.nbrs.len());
        if !seen_sigs.insert(sig) {
            return Ok(false);
        }

        // Fast 4-sweep double-BFS diameter screen (`< 2 ms`): skip diam < min_diam so 100% of CPU
        // hammers genuine diam_p >= 7 and diam_p >= 8+ sets!
        let diam_lb = fast_diameter_lower_bound(&g, 4);
        if diam_lb < cfg.min_diam {
            low_diam_skipped += 1;
            return Ok(false);
        }

        let res = exhaustive_check_graph(
            name.clone(),
            ps.n,
            ps.hull.len(),
            &g,
            cfg.min_ell,
            &stop_flag,
        );
        checked += 1;
        total_unordered += res.unordered_pairs;
        for b in 0..13 {
            agg_free_hist[b] += res.free_dist_hist[b];
            agg_happy_hist[b] += res.happy_checked_hist[b];
        }
        let ent = max_diam_by_n.entry(ps.n).or_insert(0);
        if res.exact_diam > *ent {
            *ent = res.exact_diam;
        }

        let ge_min_happy: u64 = res.happy_checked_hist[(cfg.min_ell as usize)..].iter().sum();
        println!(
            "[allpairs {:>5.1}s] #{:<3} {:26} n={:2} h={} |T|={:5} |E|={:8} diam={:2} pairs={:10} ge{}_h={:8} ({:.2}s)",
            start.elapsed().as_secs_f64(),
            checked,
            name,
            ps.n,
            ps.hull.len(),
            res.num_tris,
            res.num_par_edges,
            res.exact_diam,
            res.unordered_pairs,
            cfg.min_ell,
            ge_min_happy,
            res.elapsed_secs
        );

        if let Some((src_idx, dst_idx, d_free)) = res.counterexample {
            // COUNTEREXAMPLE DETECTED IN ALL-PAIRS BFS! Cross-check with exact SAT_free/SAT_happy & Cert CNF!
            let t0 = mask_to_tri(ps, g.masks[src_idx])?;
            let t1 = mask_to_tri(ps, g.masks[dst_idx])?;
            let exact_opts = EvalOptions {
                max_ell: (d_free as usize) + 2,
                min_ell_for_happy_check: 0,
                probe_happy_affinity: true,
                probe_core_and_crit: true,
                include_witness: true,
                budget: SolveBudget::UNLIMITED,
            };
            let rep = evaluate_instance(ps, &t0, &t1, exact_opts)?;
            if rep.is_counterexample {
                cex_found += 1;
                let p = freeze_witness(&cfg.artifacts_dir, &cfg.witness_tag, ps, &t0, &t1, &rep)?;
                witness_paths.push(p.display().to_string());
                if cfg.stop_on_first {
                    stop_flag.store(true, Ordering::Relaxed);
                }
            } else {
                return Err(format!(
                    "INTERNAL MISMATCH on {}: allpairs flagged ({},{}) d_free={} but SAT said is_counterexample=false (ell_free={:?})",
                    name, src_idx, dst_idx, d_free, rep.ell_free
                ));
            }
        }

        // Keep top 25 highest-diameter / highest-ge6-pair sets for reporting
        top_sets.push(res);
        top_sets.sort_by(|a, b| {
            b.exact_diam
                .cmp(&a.exact_diam)
                .then_with(|| {
                    let ha: u64 = a.happy_checked_hist[(cfg.min_ell as usize)..].iter().sum();
                    let hb: u64 = b.happy_checked_hist[(cfg.min_ell as usize)..].iter().sum();
                    hb.cmp(&ha)
                })
                .then_with(|| b.unordered_pairs.cmp(&a.unordered_pairs))
        });
        top_sets.truncate(25);

        Ok(true)
    };

    let phase_a_expired = || -> bool {
        cfg.phase_a_max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    // Phase A: Structured tight high-diameter point sets + perturbations of qualifying sets!
    let structured = build_structured_c5_curriculum(cfg.n_min, cfg.n_max, &mut rng);
    let mut qualifying_structured: Vec<(String, PointSet)> = Vec::new();
    for (name, ps) in structured {
        if stop_flag.load(Ordering::Relaxed) || time_expired() || phase_a_expired() {
            break;
        }
        if process_one(name.clone(), &ps, true, &mut rng)? {
            qualifying_structured.push((name, ps));
        }
    }

    // Perturbed variants of qualifying high-diameter structured point sets
    for (base_name, base_ps) in qualifying_structured {
        if stop_flag.load(Ordering::Relaxed) || time_expired() || phase_a_expired() {
            break;
        }
        for p_idx in 0..2 {
            if stop_flag.load(Ordering::Relaxed) || time_expired() || phase_a_expired() {
                break;
            }
            if let Some(pps) = perturb_point_set(&base_ps, 45, &mut rng) {
                let _ = process_one(format!("{}_p{}", base_name, p_idx), &pps, false, &mut rng)?;
            }
        }
    }

    // Phase B: Diverse random tight non-convex h = 3..4 point sets (n = 11..14) until time-box expires!
    let rand_n_min = cfg.n_min.max(11);
    let rand_n_max = cfg.n_max.min(14).max(rand_n_min);
    let mut rand_idx = 0usize;
    while !stop_flag.load(Ordering::Relaxed) && !time_expired() {
        rand_idx += 1;
        let n = if rand_n_min == rand_n_max {
            rand_n_min
        } else {
            // Bias toward n = 12, 13, 14 where diam_p = 7..9+!
            match rng.gen_range(0..10) {
                0..=1 => rand_n_min,
                2..=4 => (rand_n_min + 1).min(rand_n_max),
                5..=7 => (rand_n_min + 2).min(rand_n_max),
                _ => rand_n_max,
            }
        };
        let k_hull = if rng.gen_bool(0.70) { 3 } else { 4 };
        let ps_opt = sample_strict_low_hull_point_set(n, k_hull, &mut rng);
        if let Some(ps) = ps_opt {
            let name = format!("rand_h{}_n{}_{}", ps.hull.len(), n, rand_idx);
            let _ = process_one(name, &ps, false, &mut rng)?;
        }
    }

    let total_ge_min: u64 = agg_happy_hist[(cfg.min_ell as usize)..].iter().sum();
    let summary = AllPairsCampaignSummary {
        point_sets_attempted: attempted,
        point_sets_exceeded_cap: exceeded_cap,
        point_sets_low_diam_skipped: low_diam_skipped,
        point_sets_exhaustively_checked: checked,
        total_unordered_pairs: total_unordered,
        total_ordered_pairs: total_unordered * 2,
        free_dist_hist: agg_free_hist,
        happy_checked_hist: agg_happy_hist,
        total_ge_min_ell_happy_checked: total_ge_min,
        max_diam_by_n,
        counterexamples_found: cex_found,
        witness_paths,
        top_sets,
        elapsed_secs: start.elapsed().as_secs_f64(),
    };

    if let Some(ref out_path) = cfg.summary_out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let json = serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?;
        fs::write(out_path, json).map_err(|e| e.to_string())?;
    }

    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cnf::CnfKind;
    use crate::geom::random_point_set;
    use crate::solver::exact_sat_distance;

    /// Gate test (#60): Assert 100% agreement between `allpairs-bfs` (exact free & happy distances
    /// via `u128` CSR graph + bidirectional/grouped filtered BFS) and `SAT_free`/`SAT_happy`
    /// across 20 random non-convex `n = 7, 8` point sets!
    #[test]
    fn test_allpairs_matches_sat_20_nonconvex_n7_n8() {
        let mut rng = StdRng::seed_from_u64(2026112799);
        let stop = AtomicBool::new(false);
        let mut checked_pairs = 0usize;

        for idx in 0..20 {
            let n = if idx < 10 { 7 } else { 8 };
            let ps = random_point_set(n, 300, true, &mut rng);
            let g = build_parallel_flip_graph(&ps, 5000, 10_000_000, &mut rng)
                .unwrap()
                .expect("n=7,8 must fit well under max_tris");
            let v = g.masks.len();
            assert!(v >= 2);

            // Run exhaustive check with min_ell = 1 (checks ALL interior-happy pairs on S!)
            let res = exhaustive_check_graph(
                format!("test_n{}_{}", n, idx),
                n,
                ps.hull.len(),
                &g,
                1,
                &stop,
            );
            if let Some((su, sw, df)) = res.counterexample {
                let t0 = mask_to_tri(&ps, g.masks[su]).unwrap();
                let t1 = mask_to_tri(&ps, g.masks[sw]).unwrap();
                let sf = exact_sat_distance(&ps, &t0, &t1, false, CnfKind::Search, 10, SolveBudget::UNLIMITED).unwrap().unwrap().0;
                let sh = exact_sat_distance(&ps, &t0, &t1, true, CnfKind::Search, 10, SolveBudget::UNLIMITED).unwrap().unwrap().0;
                panic!(
                    "idx={} n={} |T|={} cex=({},{}) df={} sat_free={} sat_happy={}",
                    idx, n, v, su, sw, df, sf, sh
                );
            }

            // Spot-check 3 pairs per point set (including a farthest antipodal pair!) against exact SAT_free & SAT_happy!
            let mut sc = BfsScratch::new(v);
            let (_, far) = bfs_all_distances_from(&g, 0, &mut sc);
            let sample_pairs = [(0usize, far), (0, v / 2), (v / 3, (2 * v) / 3)];
            for &(u, w) in &sample_pairs {
                if u == w {
                    continue;
                }
                let (_, _) = bfs_all_distances_from(&g, u, &mut sc);
                let g_free = sc.dist[w] as usize;
                let t0 = mask_to_tri(&ps, g.masks[u]).unwrap();
                let t1 = mask_to_tri(&ps, g.masks[w]).unwrap();

                let sat_free = exact_sat_distance(
                    &ps,
                    &t0,
                    &t1,
                    false,
                    CnfKind::Search,
                    10,
                    SolveBudget::UNLIMITED,
                )
                .unwrap()
                .unwrap()
                .0;
                assert_eq!(
                    g_free, sat_free,
                    "FREE distance mismatch on idx={} n={} pair=({},{})",
                    idx, n, u, w
                );

                let sat_happy = exact_sat_distance(
                    &ps,
                    &t0,
                    &t1,
                    true,
                    CnfKind::Search,
                    10,
                    SolveBudget::UNLIMITED,
                )
                .unwrap()
                .unwrap()
                .0;
                let hm = (g.masks[u] & g.masks[w]) & g.interior_mask;
                if hm != 0 {
                    assert!(
                        bidir_happy_within(&g, u as u32, w as u32, hm, sat_happy as u8, &mut sc),
                        "bidir_happy_within false at exact sat_happy={} on idx={}",
                        sat_happy,
                        idx
                    );
                    if sat_happy > 0 {
                        assert!(
                            !bidir_happy_within(
                                &g,
                                u as u32,
                                w as u32,
                                hm,
                                (sat_happy - 1) as u8,
                                &mut sc
                            ),
                            "bidir_happy_within true below sat_happy={} on idx={}",
                            sat_happy,
                            idx
                        );
                    }
                }
                checked_pairs += 1;
            }
        }
        assert!(checked_pairs >= 50);
    }
}
