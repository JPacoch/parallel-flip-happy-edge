use crate::cnf::{build_cert_cnf, CnfKind};
use crate::geom::{
    check_general_position, orient2d, InstanceJson, Point, PointSet, Triangulation,
};
use crate::solver::{
    evaluate_instance, exact_sat_distance, solve_cnf, EvalOptions, SatOutcome, SolveBudget,
};
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use rand::{Rng, SeedableRng};
use serde::{Deserialize, Serialize};

/// Compute the exact orientation sign table (`-1`, `0`, `+1`) for all triples `0 <= i < j < k < n`.
pub fn order_type_signature(points: &[Point]) -> Vec<i8> {
    let n = points.len();
    let mut sig = Vec::with_capacity(n * n.saturating_sub(1) * n.saturating_sub(2) / 6);
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                let o = orient2d(points[i], points[j], points[k]);
                sig.push(if o > 0 {
                    1
                } else if o < 0 {
                    -1
                } else {
                    0
                });
            }
        }
    }
    sig
}

/// Check if `candidate` preserves EVERY single `orient2d` sign of `orig_sig` AND strict general position.
pub fn preserves_order_type(candidate: &[Point], orig_sig: &[i8]) -> bool {
    if check_general_position(candidate).is_err() {
        return false;
    }
    let n = candidate.len();
    let mut idx = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                let o = orient2d(candidate[i], candidate[j], candidate[k]);
                let s: i8 = if o > 0 {
                    1
                } else if o < 0 {
                    -1
                } else {
                    0
                };
                if s != orig_sig[idx] {
                    return false;
                }
                idx += 1;
            }
        }
    }
    idx == orig_sig.len()
}

/// Check whether moving ONLY vertex `v` to `new_p` preserves all triples involving `v`.
fn move_preserves_orientations(points: &[Point], v: usize, new_p: Point) -> bool {
    let n = points.len();
    for i in 0..n {
        if i == v {
            continue;
        }
        if points[i] == new_p {
            return false;
        }
        for j in (i + 1)..n {
            if j == v {
                continue;
            }
            let old_o = orient2d(points[i], points[j], points[v]);
            let new_o = orient2d(points[i], points[j], new_p);
            if old_o.signum() != new_o.signum() || new_o == 0 {
                return false;
            }
        }
    }
    true
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Compress integer coordinates to the smallest possible integers while **strictly preserving
/// EVERY triple `orient2d` sign** (exact order type invariance!).
pub fn compress_coordinates_preserving_order_type(points: &[Point]) -> Vec<Point> {
    let orig_sig = order_type_signature(points);
    let mut pts = points.to_vec();
    if pts.is_empty() {
        return pts;
    }

    // Step 1: Translate so min_x = 0, min_y = 0, and divide by exact GCD
    let min_x = pts.iter().map(|p| p.x).min().unwrap();
    let min_y = pts.iter().map(|p| p.y).min().unwrap();
    for p in &mut pts {
        p.x -= min_x;
        p.y -= min_y;
    }
    let mut g = 0u64;
    for p in &pts {
        g = gcd_u64(g, p.x.unsigned_abs());
        g = gcd_u64(g, p.y.unsigned_abs());
    }
    if g > 1 {
        let gi = g as i64;
        for p in &mut pts {
            p.x /= gi;
            p.y /= gi;
        }
    }
    debug_assert!(preserves_order_type(&pts, &orig_sig));

    // Step 2: Iterative global scaling down (tries scale factors num/den < 1)
    let scale_ratios: &[(i64, i64)] = &[
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (7, 8),
        (9, 10),
        (15, 16),
    ];
    loop {
        let mut scaled = false;
        for &(num, den) in scale_ratios {
            let cand: Vec<Point> = pts
                .iter()
                .map(|p| Point::new((p.x * num) / den, (p.y * num) / den))
                .collect();
            if cand != pts && preserves_order_type(&cand, &orig_sig) {
                pts = cand;
                scaled = true;
                break;
            }
        }
        if !scaled {
            break;
        }
    }

    // Step 3: Per-vertex binary-search coordinate compression toward 0 (both axes), to fixpoint
    for _pass in 0..32 {
        let mut improved = false;
        for v in 0..pts.len() {
            // Shrink x toward 0 via binary search on [0, pts[v].x]
            if pts[v].x > 0 {
                let mut lo = 0i64;
                let mut hi = pts[v].x;
                let mut best = hi;
                while lo <= hi {
                    let mid = lo + (hi - lo) / 2;
                    let np = Point::new(mid, pts[v].y);
                    if move_preserves_orientations(&pts, v, np) {
                        best = mid;
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    } else {
                        lo = mid + 1;
                    }
                }
                if best < pts[v].x {
                    pts[v].x = best;
                    improved = true;
                }
            }
            // Shrink y toward 0 via binary search on [0, pts[v].y]
            if pts[v].y > 0 {
                let mut lo = 0i64;
                let mut hi = pts[v].y;
                let mut best = hi;
                while lo <= hi {
                    let mid = lo + (hi - lo) / 2;
                    let np = Point::new(pts[v].x, mid);
                    if move_preserves_orientations(&pts, v, np) {
                        best = mid;
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    } else {
                        lo = mid + 1;
                    }
                }
                if best < pts[v].y {
                    pts[v].y = best;
                    improved = true;
                }
            }
            // Also try diagonal step (-1, -1) if axis-aligned steps were blocked
            if pts[v].x > 0 && pts[v].y > 0 {
                let np = Point::new(pts[v].x - 1, pts[v].y - 1);
                if move_preserves_orientations(&pts, v, np) {
                    pts[v] = np;
                    improved = true;
                }
            }
        }
        // Re-shift min to 0 after each pass
        let mx = pts.iter().map(|p| p.x).min().unwrap();
        let my = pts.iter().map(|p| p.y).min().unwrap();
        if mx > 0 || my > 0 {
            for p in &mut pts {
                p.x -= mx;
                p.y -= my;
            }
            improved = true;
        }
        if !improved {
            break;
        }
    }

    assert!(
        preserves_order_type(&pts, &orig_sig),
        "BUG: coordinate compression altered orient2d signature!"
    );
    pts
}

/// Strictly verify that `(ps, t0, t_target)` is a genuine counterexample using exact `d_p^free`
/// and Certification CNF (`CNF_happy_cert`, unlimited budget). Returns `Some(ell_free)` if confirmed.
pub fn confirm_counterexample_exact(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    max_ell: usize,
) -> Result<Option<(usize, Vec<Triangulation>, Vec<Vec<usize>>)>, String> {
    let Some((ell_free, states, flips, _)) = exact_sat_distance(
        ps,
        t0,
        t_target,
        false,
        CnfKind::Search,
        max_ell,
        SolveBudget::UNLIMITED,
    )?
    else {
        return Ok(None);
    };
    if ell_free <= 2 {
        return Ok(None);
    }
    let cert = build_cert_cnf(ps, t0, t_target, ell_free, true);
    match solve_cnf(ps, t0, t_target, &cert, &[], SolveBudget::UNLIMITED)? {
        SatOutcome::Unsat { .. } => Ok(Some((ell_free, states, flips))),
        SatOutcome::Sat { .. } | SatOutcome::BudgetExceeded { .. } => Ok(None),
    }
}

/// Complete the polygonal hole left after dropping vertex `drop_v` from `tri`, keeping ALL
/// surviving edges of `tri` intact.
fn retriangulate_after_drop(
    new_ps: &PointSet,
    old_ps: &PointSet,
    old_tri: &Triangulation,
    drop_v: usize,
    rng: &mut impl Rng,
) -> Option<Triangulation> {
    let m = new_ps.num_edges();
    let mut chosen = new_ps.hull_edges.clone();
    let mut mask = vec![false; m];
    for &he in &chosen {
        mask[he] = true;
    }

    let remap = |u: usize| -> Option<usize> {
        if u == drop_v {
            None
        } else if u > drop_v {
            Some(u - 1)
        } else {
            Some(u)
        }
    };

    for &e in &old_tri.edges {
        let (u, v) = old_ps.edges[e];
        if let (Some(nu), Some(nv)) = (remap(u), remap(v)) {
            let ne = new_ps.edge_idx(nu, nv);
            if !mask[ne] {
                if chosen.iter().any(|&ce| new_ps.crosses(ne, ce)) {
                    return None;
                }
                chosen.push(ne);
                mask[ne] = true;
            }
        }
    }

    let mut rem: Vec<usize> = (0..m).filter(|&e| !mask[e]).collect();
    rem.shuffle(rng);
    for e in rem {
        if chosen.len() == new_ps.expected_tri_edges {
            break;
        }
        if !chosen.iter().any(|&ce| new_ps.crosses(e, ce)) {
            chosen.push(e);
            mask[e] = true;
        }
    }

    Triangulation::from_edge_indices(new_ps, chosen).ok()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MinimizeReport {
    pub original_n: usize,
    pub original_ell: usize,
    pub original_max_coord: i64,
    pub final_n: usize,
    pub final_ell: usize,
    pub final_max_coord: i64,
    pub points_dropped: usize,
    pub path_shortened_by: usize,
    pub instance: InstanceJson,
    pub free_states: Vec<Vec<[usize; 2]>>,
    pub free_flips: Vec<Vec<[usize; 4]>>,
}

/// Tier D Witness Reduction:
/// 1. Confirm input is a genuine counterexample.
/// 2. Try shortening the path length `ell*` via sub-paths `(states[a], states[b])`.
/// 3. Greedily drop non-essential points while preserving the counterexample property.
/// 4. Snap integer coordinates to the smallest integers preserving all `orient2d` signs.
/// 5. Re-confirm exact counterexample property on Certification CNF.
pub fn minimize_counterexample(
    name: &str,
    ps_init: PointSet,
    t0_init: Triangulation,
    t1_init: Triangulation,
    seed: u64,
) -> Result<MinimizeReport, String> {
    let orig_n = ps_init.n;
    let orig_max_coord = ps_init
        .points
        .iter()
        .map(|p| p.x.abs().max(p.y.abs()))
        .max()
        .unwrap_or(0);

    let Some((orig_ell, mut cur_states, _)) =
        confirm_counterexample_exact(&ps_init, &t0_init, &t1_init, 20)?
    else {
        return Err("Input instance is NOT a counterexample to Conjecture 3!".into());
    };

    let mut cur_ps = ps_init;
    let mut cur_t0 = t0_init;
    let mut cur_t1 = t1_init;
    let mut cur_ell = orig_ell;
    let mut rng = StdRng::seed_from_u64(seed);

    // Stage D1: Shorten path length via strict subpaths of the optimal free path
    'shorten: loop {
        for sub_len in 3..cur_ell {
            for a in 0..=(cur_ell - sub_len) {
                let b = a + sub_len;
                let st_a = &cur_states[a];
                let st_b = &cur_states[b];
                if let Some((new_ell, new_states, _)) =
                    confirm_counterexample_exact(&cur_ps, st_a, st_b, sub_len)?
                {
                    if new_ell < cur_ell {
                        cur_t0 = st_a.clone();
                        cur_t1 = st_b.clone();
                        cur_ell = new_ell;
                        cur_states = new_states;
                        continue 'shorten;
                    }
                }
            }
        }
        break;
    }

    // Stage D2: Greedily drop non-essential points
    let fast_opts = EvalOptions {
        max_ell: cur_ell + 2,
        min_ell_for_happy_check: 6, // Theorem C: Conjecture 3 holds for all ell <= 5
        probe_happy_affinity: false,
        probe_core_and_crit: false,
        include_witness: false,
        budget: SolveBudget {
            conflict_limit: Some(150_000),
            time_limit_ms: Some(5_000),
        },
    };

    'drop_loop: loop {
        if cur_ps.n <= 5 {
            break;
        }
        for v in 0..cur_ps.n {
            let new_pts: Vec<Point> = cur_ps
                .points
                .iter()
                .enumerate()
                .filter_map(|(i, &p)| if i != v { Some(p) } else { None })
                .collect();
            let Ok(new_ps) = PointSet::new(new_pts) else {
                continue;
            };
            // Try up to 12 hole-completion pairs
            for _attempt in 0..12 {
                let Some(nt0) = retriangulate_after_drop(&new_ps, &cur_ps, &cur_t0, v, &mut rng)
                else {
                    break;
                };
                let Some(nt1) = retriangulate_after_drop(&new_ps, &cur_ps, &cur_t1, v, &mut rng)
                else {
                    break;
                };
                if let Ok(rep) = evaluate_instance(&new_ps, &nt0, &nt1, fast_opts) {
                    if rep.is_counterexample {
                        if let Some((new_ell, _, _)) =
                            confirm_counterexample_exact(&new_ps, &nt0, &nt1, cur_ell + 2)?
                        {
                            cur_ps = new_ps;
                            cur_t0 = nt0;
                            cur_t1 = nt1;
                            cur_ell = new_ell;
                            continue 'drop_loop;
                        }
                    }
                }
            }
        }
        break;
    }

    // Stage D3: Snap integer coordinates preserving EVERY orient2d sign
    let snapped_pts = compress_coordinates_preserving_order_type(&cur_ps.points);
    let final_ps = PointSet::new(snapped_pts)?;
    let final_t0 = Triangulation::from_raw_edges(&final_ps, &cur_t0.to_raw_edges(&cur_ps))?;
    let final_t1 = Triangulation::from_raw_edges(&final_ps, &cur_t1.to_raw_edges(&cur_ps))?;

    // Final ironclad re-verification on snapped point set
    let Some((final_ell, final_states, final_flips)) =
        confirm_counterexample_exact(&final_ps, &final_t0, &final_t1, cur_ell)?
    else {
        return Err("Internal error: coordinate snapping lost counterexample property!".into());
    };

    let final_max_coord = final_ps
        .points
        .iter()
        .map(|p| p.x.abs().max(p.y.abs()))
        .max()
        .unwrap_or(0);

    let final_states_raw = final_states
        .iter()
        .map(|s| s.to_raw_edges(&final_ps))
        .collect();
    let final_flips_raw = final_flips
        .iter()
        .map(|step| {
            step.iter()
                .map(|&fl_idx| {
                    let f = final_ps.flips[fl_idx];
                    [f.old_u, f.old_v, f.new_u, f.new_v]
                })
                .collect()
        })
        .collect();

    Ok(MinimizeReport {
        original_n: orig_n,
        original_ell: orig_ell,
        original_max_coord: orig_max_coord,
        final_n: final_ps.n,
        final_ell,
        final_max_coord,
        points_dropped: orig_n.saturating_sub(final_ps.n),
        path_shortened_by: orig_ell.saturating_sub(final_ell),
        instance: InstanceJson::from_parts(
            format!("{}_min_n{}_ell{}", name, final_ps.n, final_ell),
            &final_ps,
            &final_t0,
            &final_t1,
        ),
        free_states: final_states_raw,
        free_flips: final_flips_raw,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::random_point_set;

    #[test]
    fn test_coordinate_compression_preserves_order_type_strictly() {
        let mut rng = StdRng::seed_from_u64(314159);
        for n in [6, 9, 12] {
            let ps = random_point_set(n, 50_000, true, &mut rng);
            let orig_sig = order_type_signature(&ps.points);
            let orig_max = ps
                .points
                .iter()
                .map(|p| p.x.abs().max(p.y.abs()))
                .max()
                .unwrap();

            let snapped = compress_coordinates_preserving_order_type(&ps.points);
            assert!(preserves_order_type(&snapped, &orig_sig));

            let snapped_max = snapped
                .iter()
                .map(|p| p.x.abs().max(p.y.abs()))
                .max()
                .unwrap();
            assert!(
                snapped_max < orig_max,
                "Expected significant compression: orig_max={}, snapped_max={}",
                orig_max,
                snapped_max
            );

            // Verify PointSet combinatorics (hull & empty convex quad flips) are 100% identical!
            let ps2 = PointSet::new(snapped).unwrap();
            assert_eq!(ps.hull_edges, ps2.hull_edges);
            assert_eq!(ps.flips, ps2.flips);
        }
    }
}
