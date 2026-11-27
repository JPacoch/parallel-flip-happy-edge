use crate::cnf::{build_cert_cnf, build_search_cnf, crossing_lower_bound, CnfKind};
use crate::flip::{apply_parallel_flip, valid_unit_flips_in, verify_parallel_path};
use crate::geom::{
    check_general_position, is_empty_convex_quad, orient2d, point_in_or_on_triangle,
    random_point_set, random_triangulation, random_triangulation_with_forced, DirectedFlip,
    InstanceJson, Point, PointSet, Triangulation,
};
use crate::solver::{
    compute_critical_gap_quads, compute_unsat_core_hitlist, evaluate_instance, exact_sat_distance,
    extract_core_destroy_target, extract_quad_block_pair, solve_cnf, CoreHitlist, EvalOptions,
    EvalReport, SatOutcome, SolveBudget,
};
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use rand::{Rng, SeedableRng};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// Frozen counterexample record written immediately to `artifacts/witness_raw_<timestamp>.json`.
/// Includes exact `InstanceJson` top-level fields (`name`, `points`, `t0`, `t_target`) so
/// `py-lab/verify_independent.py --verify-witness`, `rust-hunter export-cert`, and
/// `rust-hunter minimize` can read it directly!
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrozenWitnessJson {
    pub name: String,
    pub points: Vec<[i64; 2]>,
    pub t0: Vec<[usize; 2]>,
    pub t_target: Vec<[usize; 2]>,
    pub ell_free: usize,
    pub d_happy_exact: Option<usize>,
    pub happy_edges: Vec<[usize; 2]>,
    pub interior_happy_edges: Vec<[usize; 2]>,
    pub free_states: Vec<Vec<[usize; 2]>>,
    pub free_flips: Vec<Vec<[usize; 4]>>,
    pub eval_report: EvalReport,
}

/// Immediately freeze a confirmed counterexample to `<artifacts_dir>/witness_raw_<timestamp>_<tag>.json`.
pub fn freeze_witness(
    artifacts_dir: &Path,
    tag: &str,
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    report: &EvalReport,
) -> Result<PathBuf, String> {
    fs::create_dir_all(artifacts_dir).map_err(|e| e.to_string())?;
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs();
    let ell_free = report.ell_free.unwrap_or(0);

    // Best-effort check for exact d_happy (bounded budget so we never stall freezing)
    let d_happy_exact = exact_sat_distance(
        ps,
        t0,
        t_target,
        true,
        CnfKind::Search,
        ell_free + 4,
        SolveBudget {
            conflict_limit: Some(500_000),
            time_limit_ms: Some(15_000),
        },
    )
    .ok()
    .flatten()
    .map(|x| x.0);

    let happy_edges: Vec<[usize; 2]> = t0
        .happy_edges(t_target)
        .into_iter()
        .map(|e| {
            let (u, v) = ps.edges[e];
            [u, v]
        })
        .collect();
    let interior_happy_edges: Vec<[usize; 2]> = t0
        .interior_happy_edges(t_target, ps)
        .into_iter()
        .map(|e| {
            let (u, v) = ps.edges[e];
            [u, v]
        })
        .collect();

    let int_happy_len = interior_happy_edges.len();
    let name = format!("witness_n{}_ell{}_{}_{}", ps.n, ell_free, tag, ts);
    let witness = FrozenWitnessJson {
        name: name.clone(),
        points: ps.points.iter().map(|p| p.to_arr()).collect(),
        t0: t0.to_raw_edges(ps),
        t_target: t_target.to_raw_edges(ps),
        ell_free,
        d_happy_exact,
        happy_edges,
        interior_happy_edges,
        free_states: report.free_states_raw.clone().unwrap_or_default(),
        free_flips: report.free_flips_raw.clone().unwrap_or_default(),
        eval_report: report.clone(),
    };

    static WITNESS_SEQ: AtomicUsize = AtomicUsize::new(0);
    let wseq = WITNESS_SEQ.fetch_add(1, Ordering::Relaxed);
    let filename = format!(
        "witness_raw_{}_{}_n{}_ell{}_{}.json",
        ts, tag, ps.n, ell_free, wseq
    );
    let path = artifacts_dir.join(filename);
    let json = serde_json::to_string_pretty(&witness).map_err(|e| e.to_string())?;
    fs::write(&path, json).map_err(|e| e.to_string())?;

    // Also verify Cert CNF builds cleanly for logging
    let cert = build_cert_cnf(ps, t0, t_target, ell_free, true);
    eprintln!(
        "\n========================================================================\n\
         !!! COUNTEREXAMPLE FROZEN TO {} !!!\n\
         name={} | n={} | ell*={} | d_happy={:?} | int_happy={} | cert_cnf=({} vars, {} clauses)\n\
         ========================================================================\n",
        path.display(),
        name,
        ps.n,
        ell_free,
        d_happy_exact,
        int_happy_len,
        cert.num_vars,
        cert.clauses.len()
    );

    Ok(path)
}

/// Exact combinatorial structural fitness score guiding Tier B/C search (#26, #28, #29, #31, #41).
/// Incorporates Theorem C (#41): every counterexample requires `ell* >= 6` and `consec >= 5`.
/// 1. Counterexample (`is_counterexample`): `1e9`
/// 2. GP-Unentailed Critical Gap Quads (`crit_unentailed >= 1`): `+6000 + 500*k`
/// 3. Non-trivial Critical Gap Quads (`crit_nontriv >= 1`, certifying `|Core| == 1`): `+3500 + 400*k` (uncapped up to 16!)
/// 4. UNSAT-Core Backbone Hitlist (`core_exists`, minimizing `|Core|`): `+1600 + 1800 / |Core|`
/// 5. Theorem C long-duration happy breaks (`ell* >= 6` & `consec >= 5`): `+300`
/// 6. Small capped SAT hardness tie-breaker (`<= 80.0`) so VSIDS noise can NEVER outrank structural metrics.
pub fn compute_fitness(report: &EvalReport) -> f64 {
    if report.is_counterexample {
        return 1_000_000_000.0;
    }
    let Some(ell) = report.ell_free else {
        return -1000.0;
    };
    if report.budget_exceeded || report.interior_happy_count == 0 {
        return -500.0 + (ell as f64);
    }
    // Theorem C (#41): ell* <= 5 cannot be a counterexample; keep mild gradient so small seeds climb >= 6
    if report.skipped_trivial || ell <= 5 {
        return 10.0 * (ell as f64) + if report.natural_breaks_happy { 15.0 } else { 0.0 };
    }

    let mut score = 100.0;
    score += 20.0 * (ell.min(16) as f64);

    // PRIMARY SIGNAL 0: GP-Unentailed Critical Gap Quads (#31/#34: genuinely deformable toward UNSAT!)
    // Strictly outranks ANY crit_unentailed == 0 instance (even crit_nontriv == 16!)
    if report.crit_unentailed > 0 {
        score += 12_000.0
            + 1000.0 * (report.crit_unentailed.min(12) as f64)
            + 200.0 * (report.crit_nontriv.min(16) as f64);
    } else if report.crit_nontriv > 0 {
        // PRIMARY SIGNAL 1: Non-trivial Critical Gap Quads (exact |Core| == 1 obstruction!)
        score += 3500.0 + 400.0 * (report.crit_nontriv.min(16) as f64);
    } else if let Some(csz) = report.core_size {
        if csz == 0 {
            return 1_000_000_000.0;
        }
        score += 1600.0 + 1800.0 / (csz as f64);
    }

    if report.crit_all > 0 {
        score += 30.0 * (report.crit_all.min(16) as f64);
    }
    if report.happy_backbone_count > 0 {
        score += 8.0 * (report.happy_backbone_count.min(20) as f64);
    }

    // SECONDARY SIGNAL: Theorem C long-duration (>= 5 consecutive rounds) happy-break affinity
    if report.can_force_long_happy_break {
        score += 300.0;
    } else if report.can_force_happy_break {
        score += 120.0;
    }
    if report.natural_max_consec_broken >= 5 {
        score += 160.0 + 25.0 * ((report.natural_max_consec_broken - 4).min(6) as f64);
    } else if report.natural_breaks_happy {
        score += 50.0 + 10.0 * (report.natural_max_consec_broken as f64);
    }

    // TERTIARY TIE-BREAKER: reward makespan/triangle-conflict serialization hardness (#54)
    // ONLY up to +240 on genuine `core_exists` instances (and <= 60 otherwise so NoCore VSIDS reward-hacking stays impossible!)
    let c_free = (report.free_stats.conflicts as f64) + 1.0;
    let c_happy = (report.happy_stats.conflicts as f64) + 1.0;
    if report.core_exists {
        let ratio_bonus = if c_happy > c_free {
            (28.0 * (c_happy / c_free).ln()).min(160.0)
        } else {
            0.0
        };
        let abs_bonus = (12.0 * c_happy.ln()).min(80.0);
        score += ratio_bonus + abs_bonus;
    } else {
        let ratio_bonus = if c_happy > c_free {
            (10.0 * (c_happy / c_free).ln()).min(40.0)
        } else {
            0.0
        };
        let abs_bonus = (3.0 * c_happy.ln()).min(20.0);
        score += ratio_bonus + abs_bonus;
    }

    if (1..=6).contains(&report.interior_happy_count) {
        score += 20.0;
    }
    let interior_pts = report.n.saturating_sub(report.hull_size);
    if interior_pts >= 3 {
        score += 8.0 * (interior_pts.min(16) as f64);
    }

    score
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScoredCandidate {
    pub fitness: f64,
    pub instance: InstanceJson,
    pub report: EvalReport,
}

/// Exact integer approximation to `(radius * cos(theta), radius * sin(theta))` using a fixed
/// 24-gon integer direction table scaled cleanly (zero floating point anywhere!).
fn integer_ring_point(radius: i64, step_idx: usize, steps: usize, phase_shift_24: usize) -> Point {
    // 24 evenly spaced directions on circle of radius 1000 (exact integer lattice points)
    const DIR24: [(i64, i64); 24] = [
        (1000, 0),
        (966, 259),
        (866, 500),
        (707, 707),
        (500, 866),
        (259, 966),
        (0, 1000),
        (-259, 966),
        (-500, 866),
        (-707, 707),
        (-866, 500),
        (-966, 259),
        (-1000, 0),
        (-966, -259),
        (-866, -500),
        (-707, -707),
        (-500, -866),
        (-259, -966),
        (0, -1000),
        (259, -966),
        (500, -866),
        (707, -707),
        (866, -500),
        (966, -259),
    ];
    let slot = ((step_idx * 24) / steps.max(1) + phase_shift_24) % 24;
    let (dx, dy) = DIR24[slot];
    Point::new((radius * dx) / 1000, (radius * dy) / 1000)
}

/// Exact integer approximation to `(radius * cos(theta), radius * sin(theta))` on a 36-direction
/// (10-degree step) exact integer lattice of radius 10_000 (zero floating point!).
fn integer_ring36_point(radius: i64, slot36: usize) -> Point {
    const DIR36: [(i64, i64); 36] = [
        (10000, 0),
        (9848, 1736),
        (9397, 3420),
        (8660, 5000),
        (7660, 6428),
        (6428, 7660),
        (5000, 8660),
        (3420, 9397),
        (1736, 9848),
        (0, 10000),
        (-1736, 9848),
        (-3420, 9397),
        (-5000, 8660),
        (-6428, 7660),
        (-7660, 6428),
        (-8660, 5000),
        (-9397, 3420),
        (-9848, 1736),
        (-10000, 0),
        (-9848, -1736),
        (-9397, -3420),
        (-8660, -5000),
        (-7660, -6428),
        (-6428, -7660),
        (-5000, -8660),
        (-3420, -9397),
        (-1736, -9848),
        (0, -10000),
        (1736, -9848),
        (3420, -9397),
        (5000, -8660),
        (6428, -7660),
        (7660, -6428),
        (8660, -5000),
        (9397, -3420),
        (9848, -1736),
    ];
    let (dx, dy) = DIR36[slot36 % 36];
    Point::new((radius * dx) / 10_000, (radius * dy) / 10_000)
}

/// Campaign 4 **Deep Nested Triangular / Quad Reflex Shell Generator** (`#50`):
/// Strictly `h = 3` or `h = 4` convex hull vertices enclosing `5..=9` concentric rotated triangular
/// or quadrilateral reflex layers (`n = 15..32`), eliminating large outer convex hulls that create
/// `O(log n)` shortcuts while maximizing interior reflex density!
/// Returns `(PointSet, wall_anchor_edges)` with 1–3 deep interior chord/spoke walls.
pub fn sample_deep_nested_shell(
    n: usize,
    rng: &mut impl Rng,
) -> Option<(PointSet, Vec<usize>)> {
    if n < 12 {
        return None;
    }
    for _attempt in 0..30 {
        let k_hull = if rng.gen_bool(0.65) { 3usize } else { 4usize };
        let stride = 36 / k_hull; // 12 for triangle, 9 for quad
        let base_phase = rng.gen_range(0..36);
        let twist_step = rng.gen_range(1..=5);
        let alternating = rng.gen_bool(0.35);

        let mut pts = Vec::with_capacity(n);
        // Layer 0: strict outer convex hull triangle/quad at R_0 = 8000
        let r0 = 8000i64;
        for c in 0..k_hull {
            let p = integer_ring36_point(r0, base_phase + c * stride);
            pts.push(Point::new(
                p.x + rng.gen_range(-35..=35),
                p.y + rng.gen_range(-35..=35),
            ));
        }

        // Inner layers strictly inside the incircle of layer 0 (inradius: 4000 for h=3, 5656 for h=4)
        let max_inner_r = if k_hull == 3 { 3550i64 } else { 4850i64 };
        let min_inner_r = 260i64;
        let rem = n - k_hull;
        let inner_layers = ((rem + k_hull - 1) / k_hull).max(1);

        let mut cur_phase = base_phase;
        let mut placed = k_hull;
        for layer in 0..inner_layers {
            let r = if inner_layers == 1 {
                max_inner_r / 2
            } else {
                max_inner_r
                    - ((max_inner_r - min_inner_r) * (layer as i64)) / ((inner_layers - 1) as i64)
            };
            if alternating && layer % 2 == 1 {
                cur_phase = (cur_phase + 36 - twist_step) % 36;
            } else {
                cur_phase = (cur_phase + twist_step) % 36;
            }
            let jitter = (r / 18).clamp(8, 95);
            for c in 0..k_hull {
                if placed >= n {
                    break;
                }
                let p = integer_ring36_point(r, cur_phase + c * stride);
                pts.push(Point::new(
                    p.x + rng.gen_range(-jitter..=jitter),
                    p.y + rng.gen_range(-jitter..=jitter),
                ));
                placed += 1;
            }
        }

        let Ok(ps) = PointSet::new(pts) else {
            continue;
        };
        if ps.hull.len() != k_hull {
            continue;
        }

        // Select 1..=3 high-crossing interior wall/chord anchors in middle layers so DPD breaks deep interior walls!
        let mut anchors: Vec<usize> = Vec::new();
        let mid_start = k_hull;
        let mid_end = n.min(k_hull + (inner_layers / 2 + 1) * k_hull);
        let mut wall_cands: Vec<(usize, usize)> = Vec::new();
        for u in 0..mid_end {
            for v in (u + 1)..n {
                if u < k_hull && v < k_hull {
                    continue;
                }
                if v < mid_start {
                    continue;
                }
                let e = ps.edge_idx(u, v);
                if !ps.is_hull_edge(e) && !ps.flips_removing[e].is_empty() {
                    let deg = ps.crossings[e].len();
                    if deg >= 6 {
                        wall_cands.push((deg, e));
                    }
                }
            }
        }
        wall_cands.sort_by(|a, b| b.0.cmp(&a.0));
        let top_pool = wall_cands.len().min(18);
        if top_pool > 0 {
            let want_w = rng.gen_range(1..=3);
            let mut idxs: Vec<usize> = (0..top_pool).collect();
            idxs.shuffle(rng);
            for idx in idxs {
                if anchors.len() >= want_w {
                    break;
                }
                let e = wall_cands[idx].1;
                if !anchors.iter().any(|&ae| ps.crosses(e, ae)) {
                    anchors.push(e);
                }
            }
        }
        return Some((ps, anchors));
    }
    None
}

/// Campaign 4 **Folded Hairpin / Wormhole Reflex Corridor Generator** (`#50`):
/// Two parallel reflex double-chain arms folded into a U-turn / S-turn around a thin central
/// happy spine wall `H_wall`, enclosed in a tight `h = 3..5` outer hull so locking `H_wall` forces
/// reconfiguration around the U-turn cap while breaking 1–2 spine edges opens a cross-arm wormhole!
/// Returns `(PointSet, spine_wall_edges)`.
pub fn sample_folded_hairpin(
    n: usize,
    rng: &mut impl Rng,
) -> Option<(PointSet, Vec<usize>)> {
    if n < 14 {
        return None;
    }
    for _attempt in 0..30 {
        let mut pts = Vec::with_capacity(n);
        let s_turn = n >= 20 && rng.gen_bool(0.35);
        let use_tri_hull = rng.gen_bool(0.65);

        // 1. Tight outer bounding hull (3 or 4 vertices) blocking external hull shortcuts!
        if use_tri_hull {
            pts.push(Point::new(rng.gen_range(-80..=80), 3400 + rng.gen_range(-60..=60))); // 0: top apex
            pts.push(Point::new(-2900 + rng.gen_range(-60..=60), -2500 + rng.gen_range(-60..=60))); // 1: bottom-left
            pts.push(Point::new(2900 + rng.gen_range(-60..=60), -2500 + rng.gen_range(-60..=60))); // 2: bottom-right
        } else {
            pts.push(Point::new(-2200 + rng.gen_range(-60..=60), 2700 + rng.gen_range(-60..=60))); // 0
            pts.push(Point::new(2200 + rng.gen_range(-60..=60), 2700 + rng.gen_range(-60..=60))); // 1
            pts.push(Point::new(-2500 + rng.gen_range(-60..=60), -2500 + rng.gen_range(-60..=60))); // 2
            pts.push(Point::new(2500 + rng.gen_range(-60..=60), -2500 + rng.gen_range(-60..=60))); // 3
        }
        let hull_k = pts.len();

        // 2. Central Happy Spine Wall H_wall: s vertices running vertically along x ≈ 0
        let spine_len = ((n - hull_k) / 4).clamp(3, 5);
        let spine_start = pts.len();
        for i in 0..spine_len {
            let y = -1650 + (2650 * (i as i64)) / ((spine_len - 1) as i64) + rng.gen_range(-35..=35);
            let x = if i % 2 == 0 {
                rng.gen_range(15..=65)
            } else {
                -rng.gen_range(15..=65)
            };
            pts.push(Point::new(x, y));
        }

        // 3. U-turn cap (and optional bottom S-turn notch) routing around the top of H_wall
        let mut rem = n - pts.len();
        let cap_k = if rem >= 6 { 2 } else { 1 };
        for c in 0..cap_k {
            let side = if c == 0 { -1i64 } else { 1i64 };
            pts.push(Point::new(
                side * rng.gen_range(260..=580),
                1480 + rng.gen_range(-80..=160),
            ));
        }
        rem = n - pts.len();

        // 4. Left & Right folded reflex double-chain arms flanking H_wall
        let left_n = rem / 2;
        let right_n = rem - left_n;
        for &(count, sign) in &[(left_n, -1i64), (right_n, 1i64)] {
            // Split arm into inner reflex chain (pinched near H_wall to create reflex-unlock quads!)
            // and outer reflex chain (bowed inward along the corridor!)
            let inner_k = (count + 1) / 2;
            let outer_k = count - inner_k;
            for j in 0..inner_k {
                let t_num = j as i64;
                let t_den = (inner_k.max(2) - 1) as i64;
                let y_base = -1550 + (2550 * t_num) / t_den + if sign > 0 { 110 } else { -110 };
                // Parabolic bow inward toward H_wall at midpoint
                let bow = 4 * t_num * (t_den - t_num);
                let x_abs = 280 - (120 * bow) / (t_den * t_den).max(1) + rng.gen_range(-25..=35);
                let s_shift = if s_turn && j >= inner_k / 2 { sign * 90 } else { 0 };
                pts.push(Point::new(
                    sign * x_abs + s_shift,
                    y_base + rng.gen_range(-40..=40),
                ));
            }
            for j in 0..outer_k {
                let t_num = j as i64;
                let t_den = (outer_k.max(2) - 1) as i64;
                let y_base = -1500 + (2500 * t_num) / t_den;
                // Outer wall bowed INWARD toward the arm centerline (forming double-chain reflex channel!)
                let bow = 4 * t_num * (t_den - t_num);
                let x_abs = 1150 - (420 * bow) / (t_den * t_den).max(1) + rng.gen_range(-45..=45);
                pts.push(Point::new(sign * x_abs, y_base + rng.gen_range(-45..=45)));
            }
        }

        if pts.len() != n {
            continue;
        }
        let Ok(ps) = PointSet::new(pts) else {
            continue;
        };
        if ps.hull.len() > 5 || !ps.is_non_convex() {
            continue;
        }

        // Build non-crossing central happy spine wall H_wall edges as anchor_edges!
        let mut wall_edges = Vec::new();
        for i in 0..(spine_len - 1) {
            let e = ps.edge_idx(spine_start + i, spine_start + i + 1);
            if !ps.is_hull_edge(e) && !wall_edges.iter().any(|&we| ps.crosses(e, we)) {
                wall_edges.push(e);
            }
        }
        // Put the middle spine edge FIRST so sample_dpd_path punches the wormhole straight through the center!
        if wall_edges.len() >= 2 {
            let mid = wall_edges.len() / 2;
            wall_edges.swap(0, mid);
        }
        return Some((ps, wall_edges));
    }
    None
}

/// Parametric **Reflex-Sleeve Point-Set Generator** (#41 & #44 Double-Pivot Detachment blueprint):
/// Explicitly constructs the atomic reflex-unlock core around central edge `h = (0, 1)` (`u -> v`):
/// - `u = (0, -500)`, `v = (0, +500)` (with jitter)
/// - `a = 2` (left of `uv`), `b = 3` (right of `uv`) forming empty convex quad `(u, b, v, a)`
/// - `x = 4` (lower-left) with **`orient2d(v, a, x) < 0`** (`a` strictly reflex in `(u,v,a,x)`,
///   blocking `ua -> vx` when `uv` is locked!) AND **`(u, b, a, x)` strictly convex** (`ua -> bx` unlocked!)
/// - `y = 5` (upper-right) with **`orient2d(u, b, y) < 0`** (`b` strictly reflex in `(u,b,y,v)`,
///   blocking `vb -> uy` when `uv` is locked!) AND **`(v, a, b, y)` strictly convex** (`vb -> ay` unlocked!)
/// - Remaining `n - 6` vertices placed as outer sleeve wings (`z, w, ...`) enabling `chi_3 >= 4` and full
///   detachment `{c, d} ∩ {a, b} == ∅` (or a coupled 2-sleeve corridor when `n >= 12`).
/// Returns `(PointSet, Some(anchor_edges))` where `anchor_edges` can seed `T_0` with the reflex core!
pub fn sample_reflex_sleeve_point_set(
    n: usize,
    rng: &mut impl Rng,
) -> Option<(PointSet, Vec<usize>)> {
    if n < 8 {
        return None;
    }
    for _attempt in 0..40 {
        let mut pts = Vec::with_capacity(n);
        let u = Point::new(rng.gen_range(-20..=20), -500 + rng.gen_range(-30..=30));
        let v = Point::new(rng.gen_range(-20..=20), 500 + rng.gen_range(-30..=30));

        // Left reflex pivot a & right reflex pivot b (pinched near uv, ay slightly above by so (x,b,y,a) is convex!)
        let ax = -rng.gen_range(40..=150);
        let ay = rng.gen_range(-30..=190);
        let a = Point::new(ax, ay);

        let bx = rng.gen_range(40..=180);
        let by = rng.gen_range(-190..=30);
        let b = Point::new(bx, by);

        // Ensure Q0 = (u, b, v, a) is strictly CCW convex
        if orient2d(u, b, v) <= 0
            || orient2d(b, v, a) <= 0
            || orient2d(v, a, u) <= 0
            || orient2d(a, u, b) <= 0
        {
            continue;
        }

        // Left outer vertex x: strictly reflex relative to (v, a) [orient2d(v, a, x) < 0],
        // YET (u, b, a, x) strictly CCW convex!
        let mut x_opt = None;
        for _ in 0..25 {
            let cand = Point::new(
                ax - rng.gen_range(120..=400),
                ay - rng.gen_range(140..=400),
            );
            if orient2d(v, a, cand) < 0
                && orient2d(u, b, a) > 0
                && orient2d(b, a, cand) > 0
                && orient2d(a, cand, u) > 0
                && orient2d(cand, u, b) > 0
            {
                x_opt = Some(cand);
                break;
            }
        }
        let Some(x) = x_opt else {
            continue;
        };

        // Right outer vertex y: strictly reflex relative to (u, b) [orient2d(u, b, y) < 0],
        // YET (v, a, b, y) strictly CCW convex AND (x, b, y, a) strictly CCW convex (enabling Round-2 ab -> xy swap!).
        let mut y_opt = None;
        for _ in 0..30 {
            let cand = Point::new(
                bx + rng.gen_range(120..=400),
                by + rng.gen_range(140..=400),
            );
            if orient2d(u, b, cand) < 0
                && orient2d(v, a, b) > 0
                && orient2d(a, b, cand) > 0
                && orient2d(b, cand, v) > 0
                && orient2d(cand, v, a) > 0
                && orient2d(x, b, cand) > 0
                && orient2d(cand, a, x) > 0
            {
                y_opt = Some(cand);
                break;
            }
        }
        let Some(y) = y_opt else {
            continue;
        };

        pts.push(u); // 0
        pts.push(v); // 1
        pts.push(a); // 2
        pts.push(b); // 3
        pts.push(x); // 4
        pts.push(y); // 5

        // Place remaining n - 6 outer wing / detachment / coupled-sleeve vertices outside the 6 core triangles
        // (u,b,v), (u,v,a), (u,a,x), (v,b,y), (x,b,a), (a,b,y) so Q0, ua->bx, vb->ay, and ab->xy stay 100% EMPTY!
        let coupled = n >= 12 && rng.gen_bool(0.35);
        let alt_entry = rng.gen_bool(0.45);
        let mut ok_all = true;
        let mut placed = 6usize;
        for k in 0..(n - 6) {
            let mut found_p = None;
            for _ in 0..45 {
                let p = if k == 0 {
                    // Vertex 6 = z:
                    // - !alt_entry: lower-right outside ub AND left of ray v->b (orient2d(v,b,z) < 0 => b ∉ Δ(u,z,v)!)
                    // - alt_entry: lower-left outside ux (enables ux -> bz entry!)
                    if !alt_entry {
                        Point::new(
                            rng.gen_range(20..=(bx + 120)),
                            rng.gen_range(-470..=(by - 120).min(-200)),
                        )
                    } else {
                        Point::new(x.x - rng.gen_range(80..=280), -rng.gen_range(340..=580))
                    }
                } else if k == 1 {
                    // Vertex 7 = w:
                    // - !alt_entry: upper-left outside va AND right of ray u->a (orient2d(u,a,w) < 0 => a ∉ Δ(u,v,w)!)
                    // - alt_entry: upper-right outside vy (enables vy -> aw entry!)
                    if !alt_entry {
                        Point::new(
                            -rng.gen_range(20..=(-ax + 120)),
                            rng.gen_range((ay + 120).max(200)..=470),
                        )
                    } else {
                        Point::new(y.x + rng.gen_range(80..=280), rng.gen_range(340..=580))
                    }
                } else if coupled && k < 6 {
                    // Second adjacent reflex sleeve shifted right/left to enable staggered multi-happy waves
                    match k {
                        2 => Point::new(bx + rng.gen_range(220..=380), -520 + rng.gen_range(-40..=40)),
                        3 => Point::new(bx + rng.gen_range(220..=380), 520 + rng.gen_range(-40..=40)),
                        4 => Point::new(bx + rng.gen_range(400..=580), rng.gen_range(-180..=180)),
                        _ => Point::new(ax - rng.gen_range(260..=480), rng.gen_range(-180..=260)),
                    }
                } else {
                    // High-diameter outer wings & clean detachment candidates so ell* stays >= 6!
                    match k % 6 {
                        0 => Point::new(ax - rng.gen_range(180..=620), rng.gen_range(120..=620)),
                        1 => Point::new(bx + rng.gen_range(180..=620), -rng.gen_range(120..=620)),
                        2 => Point::new(-rng.gen_range(480..=920), rng.gen_range(-650..=650)),
                        3 => Point::new(rng.gen_range(480..=920), rng.gen_range(-650..=650)),
                        4 => Point::new(rng.gen_range(-420..=420), rng.gen_range(600..=940)),
                        _ => Point::new(rng.gen_range(-420..=420), -rng.gen_range(600..=940)),
                    }
                };
                // Must NOT enter any of the 6 core triangles: (0,3,1), (0,1,2), (0,2,4), (1,3,5), (4,3,2), (2,3,5)
                let mut tmp = pts.clone();
                tmp.push(p);
                let wi = placed;
                if point_in_or_on_triangle(&tmp, 0, 3, 1, wi)
                    || point_in_or_on_triangle(&tmp, 0, 1, 2, wi)
                    || point_in_or_on_triangle(&tmp, 0, 2, 4, wi)
                    || point_in_or_on_triangle(&tmp, 1, 3, 5, wi)
                    || point_in_or_on_triangle(&tmp, 4, 3, 2, wi)
                    || point_in_or_on_triangle(&tmp, 2, 3, 5, wi)
                {
                    continue;
                }
                if k == 0 && !alt_entry {
                    // Ensure (u, z, b, x) is CCW convex AND b ∉ Δ(u, z, v) [orient2d(v, b, z) < 0]!
                    if orient2d(u, p, b) <= 0
                        || orient2d(p, b, x) <= 0
                        || orient2d(b, x, u) <= 0
                        || orient2d(x, u, p) <= 0
                        || orient2d(v, b, p) >= 0
                    {
                        continue;
                    }
                }
                if k == 1 && !alt_entry {
                    // Ensure (v, w, a, y) is CCW convex AND a ∉ Δ(u, v, w) [orient2d(u, a, w) < 0]!
                    if orient2d(v, p, a) <= 0
                        || orient2d(p, a, y) <= 0
                        || orient2d(a, y, v) <= 0
                        || orient2d(y, v, p) <= 0
                        || orient2d(u, a, p) >= 0
                    {
                        continue;
                    }
                }
                if check_general_position(&tmp).is_ok() {
                    found_p = Some(p);
                    break;
                }
            }
            if let Some(p) = found_p {
                pts.push(p);
                placed += 1;
            } else {
                ok_all = false;
                break;
            }
        }
        if !ok_all {
            continue;
        }
        if let Ok(ps) = PointSet::new(pts) {
            // Confirm core quads (0,1)->(2,3), (0,2)->(3,4), (1,3)->(2,5), AND (2,3)->(4,5) are empty convex quads!
            if is_empty_convex_quad(&ps.points, 0, 1, 2, 3)
                && is_empty_convex_quad(&ps.points, 0, 2, 3, 4)
                && is_empty_convex_quad(&ps.points, 1, 3, 2, 5)
                && is_empty_convex_quad(&ps.points, 2, 3, 4, 5)
            {
                let mut anchor_edges = vec![
                    ps.edge_idx(0, 1), // happy edge h = uv
                    ps.edge_idx(0, 2), // ua
                    ps.edge_idx(0, 3), // ub
                    ps.edge_idx(1, 2), // va
                    ps.edge_idx(1, 3), // vb
                    ps.edge_idx(0, 4), // ux
                    ps.edge_idx(2, 4), // ax
                    ps.edge_idx(1, 5), // vy
                    ps.edge_idx(3, 5), // by
                ];
                // Also anchor outer entry triangles (u,z,b) and (v,w,a) when empty & non-crossing!
                let try_push_edge = |anchor: &mut Vec<usize>, e: usize| {
                    if !anchor.contains(&e) && !anchor.iter().any(|&ae| ps.crosses(e, ae)) {
                        anchor.push(e);
                    }
                };
                if !alt_entry {
                    if is_empty_convex_quad(&ps.points, 0, 3, 4, 6) {
                        try_push_edge(&mut anchor_edges, ps.edge_idx(0, 6));
                        try_push_edge(&mut anchor_edges, ps.edge_idx(3, 6));
                    }
                    if is_empty_convex_quad(&ps.points, 1, 2, 5, 7) {
                        try_push_edge(&mut anchor_edges, ps.edge_idx(1, 7));
                        try_push_edge(&mut anchor_edges, ps.edge_idx(2, 7));
                    }
                }
                return Some((ps, anchor_edges));
            }
        }
    }
    None
}

/// Structured non-convex point set generator mixing:
/// - Reflex-Sleeve Double-Pivot Detachment cores (#41/#44)
/// - Nested concentric twisted shells / double circles
/// - 3-wing triple-chain pseudotriangles
/// - Pinched hourglasses, double-chains, and general non-convex sets
pub fn sample_structured_point_set(n: usize, rng: &mut impl Rng) -> PointSet {
    let mode = rng.gen_range(0..24);
    if mode < 4 && n >= 12 {
        if let Some((ps, _)) = sample_deep_nested_shell(n, rng) {
            return ps;
        }
    }
    if mode < 8 && n >= 14 {
        if let Some((ps, _)) = sample_folded_hairpin(n, rng) {
            return ps;
        }
    }
    if mode < 11 && n >= 8 {
        if let Some((ps, _)) = sample_reflex_sleeve_point_set(n, rng) {
            return ps;
        }
    }
    if mode < 13 {
        return random_point_set(n, 600, true, rng);
    }

    let try_build = |pts: Vec<Point>| -> Option<PointSet> {
        if pts.len() != n {
            return None;
        }
        PointSet::new(pts).ok().filter(|ps| ps.is_non_convex())
    };

    for _attempt in 0..40 {
        let mut pts = Vec::with_capacity(n);
        if mode < 16 {
            // Nested concentric twisted shells / double-circle spiral (e.g. 2x6, 3x4, 4x3)
            let rings = if n >= 12 {
                rng.gen_range(2..=3)
            } else {
                2
            };
            let base_per = n / rings;
            let extra = n % rings;
            let twist = rng.gen_range(1..=4);
            for r in 0..rings {
                let cnt = base_per + if r < extra { 1 } else { 0 };
                let radius = 180 + (r as i64) * 260;
                let phase = (r * twist) % 24;
                for k in 0..cnt {
                    let p = integer_ring_point(radius, k, cnt, phase);
                    pts.push(Point::new(
                        p.x + rng.gen_range(-28..=28),
                        p.y + rng.gen_range(-28..=28),
                    ));
                }
            }
        } else if mode < 19 {
            // Radial Reflex Pinwheel (#46): inner hub + 3 or 4 twisted reflex-sleeve arms -> high ell* >= 6!
            let arms = if n >= 15 && rng.gen_bool(0.5) { 4 } else { 3 };
            let hub_r = rng.gen_range(90..=160);
            let mid_r = rng.gen_range(260..=380);
            let outer_r = rng.gen_range(580..=760);
            let mut idx = 0usize;
            for arm in 0..arms {
                if idx < n {
                    let p = integer_ring_point(hub_r, arm, arms, 0);
                    pts.push(Point::new(p.x + rng.gen_range(-20..=20), p.y + rng.gen_range(-20..=20)));
                    idx += 1;
                }
                if idx < n {
                    // Reflex notch shifted 1 slot CCW from arm spoke
                    let p = integer_ring_point(mid_r, arm, arms, 1);
                    pts.push(Point::new(p.x + rng.gen_range(-24..=24), p.y + rng.gen_range(-24..=24)));
                    idx += 1;
                }
                if idx < n {
                    // Counter-reflex notch shifted 23 slots (-1) CW from arm spoke
                    let p = integer_ring_point(mid_r + 70, arm, arms, 23);
                    pts.push(Point::new(p.x + rng.gen_range(-24..=24), p.y + rng.gen_range(-24..=24)));
                    idx += 1;
                }
                if idx < n {
                    // Outer wing tip shifted 2 slots CCW (pinwheel twist!)
                    let p = integer_ring_point(outer_r, arm, arms, 2);
                    pts.push(Point::new(p.x + rng.gen_range(-30..=30), p.y + rng.gen_range(-30..=30)));
                    idx += 1;
                }
            }
            while idx < n {
                let r = if idx % 2 == 0 { outer_r + rng.gen_range(40..=180) } else { mid_r + rng.gen_range(-40..=160) };
                let p = integer_ring_point(r, idx, n.max(1), rng.gen_range(0..24));
                pts.push(Point::new(p.x + rng.gen_range(-35..=35), p.y + rng.gen_range(-35..=35)));
                idx += 1;
            }
        } else if mode < 21 {
            // 3-wing triple-chain pseudotriangle: 3 outer corners + 3 inward-bowing reflex chains
            let corners = [Point::new(0, 700), Point::new(-650, -450), Point::new(650, -450)];
            for &c in &corners {
                pts.push(Point::new(
                    c.x + rng.gen_range(-20..=20),
                    c.y + rng.gen_range(-20..=20),
                ));
            }
            let rem = n.saturating_sub(3);
            let per_side = rem / 3;
            let extra = rem % 3;
            for side in 0..3 {
                let a = corners[side];
                let b = corners[(side + 1) % 3];
                let cnt = per_side + if side < extra { 1 } else { 0 };
                for j in 1..=cnt {
                    // Interpolate along edge (a, b), then bow INWARD toward origin (0, 0)
                    let t_num = j as i64;
                    let t_den = (cnt + 1) as i64;
                    let lx = a.x + ((b.x - a.x) * t_num) / t_den;
                    let ly = a.y + ((b.y - a.y) * t_num) / t_den;
                    // Parabolic bow factor toward origin (peaks at midpoint)
                    let bow_num = 4 * t_num * (t_den - t_num);
                    let bow_den = t_den * t_den;
                    let pull = 45 + (35 * bow_num) / bow_den.max(1); // pull 45..80% toward origin
                    let px = (lx * (100 - pull)) / 100 + rng.gen_range(-18..=18);
                    let py = (ly * (100 - pull)) / 100 + rng.gen_range(-18..=18);
                    pts.push(Point::new(px, py));
                }
            }
        } else if mode < 23 {
            // Pinched hourglass / twin pockets across narrow waist
            let waist_k = if n >= 10 { rng.gen_range(2..=3) } else { 2 };
            let rem = n - waist_k;
            let left_k = rem / 2;
            let right_k = rem - left_k;
            for w in 0..waist_k {
                let y = -120 + (240 * (w as i64)) / (waist_k.max(2) as i64 - 1)
                    + rng.gen_range(-20..=20);
                let x = rng.gen_range(-35..=35);
                pts.push(Point::new(x, y));
            }
            for _ in 0..left_k {
                pts.push(Point::new(
                    rng.gen_range(-550..=-100),
                    rng.gen_range(-500..=500),
                ));
            }
            for _ in 0..right_k {
                pts.push(Point::new(
                    rng.gen_range(100..=550),
                    rng.gen_range(-500..=500),
                ));
            }
        } else {
            // Double-chain + multiple bypass vertices
            let bypass = rng.gen_range(2..=4).min(n.saturating_sub(6));
            let chain_n = n - bypass;
            let top_k = chain_n / 2;
            let bot_k = chain_n - top_k;
            for j in 0..top_k {
                let x = -400
                    + if top_k > 1 {
                        (800 * (j as i64)) / ((top_k - 1) as i64)
                    } else {
                        400
                    }
                    + rng.gen_range(-12..=12);
                let y = 40 + (x * x) / 900 + rng.gen_range(-10..=10);
                pts.push(Point::new(x, y));
            }
            for j in 0..bot_k {
                let x = -390
                    + if bot_k > 1 {
                        (780 * (j as i64)) / ((bot_k - 1) as i64)
                    } else {
                        390
                    }
                    + rng.gen_range(-12..=12);
                let y = -40 - (x * x) / 900 + rng.gen_range(-10..=10);
                pts.push(Point::new(x, y));
            }
            for b in 0..bypass {
                let side = if b % 2 == 0 { -1i64 } else { 1i64 };
                pts.push(Point::new(
                    side * rng.gen_range(520..=750),
                    rng.gen_range(-350..=350),
                ));
            }
        }

        if let Some(ps) = try_build(pts) {
            return ps;
        }
    }

    random_point_set(n, 600, true, rng)
}

/// Complete a triangulation keeping `forced_edges`, greedily preferring edges that cross
/// AS MANY edges of `ref_tri` as possible (plus random jitter) to push `d_p^free >= 3`!
pub fn anti_correlated_triangulation(
    ps: &PointSet,
    forced_edges: &[usize],
    ref_tri: &Triangulation,
    rng: &mut impl Rng,
) -> Result<Triangulation, String> {
    let m = ps.num_edges();
    let mut chosen: Vec<usize> = ps.hull_edges.clone();
    let mut chosen_mask = vec![false; m];
    for &he in &chosen {
        chosen_mask[he] = true;
    }

    for &fe in forced_edges {
        if !chosen_mask[fe] {
            if chosen.iter().any(|&ce| ps.crosses(fe, ce)) {
                return Err("Forced edge crosses another forced/hull edge".into());
            }
            chosen.push(fe);
            chosen_mask[fe] = true;
        }
    }

    // Score remaining candidate edges by crossing count against ref_tri + small random noise
    let mut cands: Vec<(i64, usize)> = (0..m)
        .filter(|&e| !chosen_mask[e])
        .filter(|&e| !chosen.iter().any(|&ce| ps.crosses(e, ce)))
        .map(|e| {
            let chi = ps.crossing_count(e, ref_tri) as i64;
            let jitter = rng.gen_range(-2..=2);
            // Penalize re-picking edges already in ref_tri (except forced_edges)
            let dup_pen = if ref_tri.has_edge(e) { -10 } else { 0 };
            (chi * 4 + dup_pen + jitter, e)
        })
        .collect();
    cands.sort_by(|a, b| b.0.cmp(&a.0));

    for &(_, e) in &cands {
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

/// Generate a high-leverage triangulation pair `(T_0, T_target)` on `ps` guaranteed to have
/// `target_happy` (1..=3) FLIPPABLE, wall-like interior happy diagonals and high crossing distance.
pub fn sample_high_distance_pair(
    ps: &PointSet,
    min_happy: usize,
    max_happy: usize,
    rng: &mut impl Rng,
) -> Option<(Triangulation, Triangulation)> {
    let m = ps.num_edges();
    // Candidate flippable interior edges sorted/weighted by how many other edges they cross
    let mut flippable_interior: Vec<(usize, usize)> = (0..m)
        .filter(|&e| !ps.is_hull_edge(e) && !ps.flips_removing[e].is_empty())
        .map(|e| (ps.crossings[e].len(), e))
        .collect();
    if flippable_interior.is_empty() {
        return None;
    }
    // Sort descending by crossing degree (wall-like separators first) with shuffle among top half
    flippable_interior.sort_by(|a, b| b.0.cmp(&a.0));
    let pool_len = (flippable_interior.len() / 2).max(1).min(flippable_interior.len());
    flippable_interior[..pool_len].shuffle(rng);

    let want_h = rng.gen_range(min_happy..=max_happy);
    let mut forced: Vec<usize> = Vec::with_capacity(want_h);
    for &(_, e) in &flippable_interior {
        if forced.len() >= want_h {
            break;
        }
        if !forced.iter().any(|&fe| ps.crosses(e, fe)) {
            forced.push(e);
        }
    }
    if forced.is_empty() {
        return None;
    }

    let t0 = random_triangulation_with_forced(ps, &forced, rng).ok()?;

    // Generate several anti-correlated candidates for t_target and pick the highest crossing lower bound
    let mut best_t1: Option<(usize, usize, Triangulation)> = None;
    for _ in 0..4 {
        if let Ok(t1) = anti_correlated_triangulation(ps, &forced, &t0, rng) {
            if t1 == t0 {
                continue;
            }
            let lb = crossing_lower_bound(ps, &t0, &t1);
            let diff = t0.edges.iter().filter(|e| !t1.has_edge(**e)).count();
            let key = (lb, diff);
            if best_t1.as_ref().map_or(true, |(b_lb, b_diff, _)| key > (*b_lb, *b_diff)) {
                best_t1 = Some((lb, diff, t1));
            }
        }
    }

    best_t1.map(|(_, _, t1)| (t0, t1))
}

/// Apply 1..=k random valid single flips to `tri`, avoiding flipping any edge in `protect`.
fn random_flip_walk(
    ps: &PointSet,
    tri: &Triangulation,
    steps: usize,
    protect: &[usize],
    rng: &mut impl Rng,
) -> Triangulation {
    let mut locked = vec![false; ps.num_edges()];
    for &e in protect {
        locked[e] = true;
    }
    let mut cur = tri.clone();
    for _ in 0..steps {
        let cands = valid_unit_flips_in(ps, &cur, Some(&locked));
        if cands.is_empty() {
            break;
        }
        let fl = cands[rng.gen_range(0..cands.len())];
        if let Ok(next) = apply_parallel_flip(ps, &cur, &[fl]) {
            cur = next;
        }
    }
    cur
}

/// Repair a set of raw edges on a perturbed PointSet into a valid triangulation,
/// prioritizing `priority_edges` (e.g. happy edges) first, then surviving old edges, then greedy completion.
fn repair_triangulation(
    ps: &PointSet,
    priority_edges: &[[usize; 2]],
    old_edges: &[[usize; 2]],
    rng: &mut impl Rng,
) -> Option<Triangulation> {
    let m = ps.num_edges();
    let mut chosen = ps.hull_edges.clone();
    let mut chosen_mask = vec![false; m];
    for &he in &chosen {
        chosen_mask[he] = true;
    }

    let try_add = |u: usize, v: usize, chosen: &mut Vec<usize>, mask: &mut Vec<bool>| {
        if u >= ps.n || v >= ps.n || u == v {
            return;
        }
        let e = ps.edge_idx(u, v);
        if mask[e] {
            return;
        }
        if !chosen.iter().any(|&ce| ps.crosses(e, ce)) {
            chosen.push(e);
            mask[e] = true;
        }
    };

    for &[u, v] in priority_edges {
        try_add(u, v, &mut chosen, &mut chosen_mask);
    }
    for &[u, v] in old_edges {
        try_add(u, v, &mut chosen, &mut chosen_mask);
    }

    let mut rem: Vec<usize> = (0..m).filter(|&e| !chosen_mask[e]).collect();
    rem.shuffle(rng);
    for e in rem {
        if chosen.len() == ps.expected_tri_edges {
            break;
        }
        if !chosen.iter().any(|&ce| ps.crosses(e, ce)) {
            chosen.push(e);
            chosen_mask[e] = true;
        }
    }

    Triangulation::from_edge_indices(ps, chosen).ok()
}

/// Exact-geometry point-insertion mutation: inserts a new interior vertex `p_new` strictly inside
/// one triangle of `t0` and one triangle of `t_target`, preserving 100% of existing edges (including
/// ALL happy edges!) while introducing a new reflex blocker that can destroy unwanted shortcuts!
pub fn mutate_insert_interior_point(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    rng: &mut impl Rng,
) -> Option<(PointSet, Triangulation, Triangulation)> {
    let tris0 = ps.extract_triangles(t0);
    if tris0.is_empty() {
        return None;
    }
    let tris1 = ps.extract_triangles(t_target);
    if tris1.is_empty() {
        return None;
    }

    for _attempt in 0..16 {
        let &[a, b, c] = tris0.choose(rng)?;
        // Pick an exact integer point near the centroid of triangle (a, b, c) with small jitter
        let cx = (ps.points[a].x + ps.points[b].x + ps.points[c].x) / 3 + rng.gen_range(-6..=6);
        let cy = (ps.points[a].y + ps.points[b].y + ps.points[c].y) / 3 + rng.gen_range(-6..=6);
        let p_new = Point::new(cx, cy);

        let mut new_pts = ps.points.clone();
        new_pts.push(p_new);
        let new_v = ps.n;

        if check_general_position(&new_pts).is_err() {
            continue;
        }
        // Must lie strictly inside triangle (a, b, c)
        if !point_in_or_on_triangle(&new_pts, a, b, c, new_v) {
            continue;
        }
        // Find which triangle of t_target contains p_new
        let Some(&[d, e, f]) = tris1
            .iter()
            .find(|&&[x, y, z]| point_in_or_on_triangle(&new_pts, x, y, z, new_v))
        else {
            continue;
        };

        let new_ps = PointSet::new(new_pts).ok()?;
        let mut raw0 = t0.to_raw_edges(ps);
        raw0.push([a, new_v]);
        raw0.push([b, new_v]);
        raw0.push([c, new_v]);

        let mut raw1 = t_target.to_raw_edges(ps);
        raw1.push([d, new_v]);
        raw1.push([e, new_v]);
        raw1.push([f, new_v]);

        let new_t0 = Triangulation::from_raw_edges(&new_ps, &raw0).ok()?;
        let new_t1 = Triangulation::from_raw_edges(&new_ps, &raw1).ok()?;
        return Some((new_ps, new_t0, new_t1));
    }
    None
}

fn sorted_quad(fl: &DirectedFlip) -> [usize; 4] {
    let mut q = [fl.old_u, fl.old_v, fl.new_u, fl.new_v];
    q.sort_unstable();
    q
}

/// Targeted Core / Critical-Quad Destruction Mutation (`#28` & `#29`):
/// 1. Extracts `(P_free, TargetCore)` via `extract_core_destroy_target` (prioritizing non-trivial
///    Critical Gap Quads `crit_nontriv`, then minimal UNSAT-core hitlist `Core ⊆ AllQuads \ Quads(P_free)`,
///    falling back to `P_happy \ P_free`).
/// 2. Attacks each quad `Q_kill ∈ TargetCore` using 5 surgical strategies:
///    - **A1 (1-vertex cross-diagonal push):** push a corner across the opposite diagonal (non-convex).
///    - **A2 (Multi-vertex bend/pinch):** simultaneously pinch opposite corners inward / bend adjacent
///      corners together to collapse a convex angle of `Q_kill` past 180° while keeping `Q_free` intact!
///    - **B (Pull nearby vertex `w` into `Q_kill`):** makes `Q_kill` non-empty.
///    - **C (Insert new blocker vertex inside `Q_kill`):** splits only the local containing triangle in
///      `T0` and `T_target` while staying outside all quads of `P_free`.
///    - **D (Add new interior happy edge crossing `Q_kill`):** flips/repairs `T0` and `T_target` to share
///      a new interior happy edge strictly crossing `Q_kill`, permanently forbidding `Q_kill` in `SAT_happy`!
pub fn mutate_quad_block<R: Rng>(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell_star: usize,
    n_max: usize,
    budget: SolveBudget,
    rng: &mut R,
) -> Option<(PointSet, Triangulation, Triangulation)> {
    // Priority 1: Exact Critical Gap Quads / UNSAT-Core Hitlist `Core ⊆ U`
    let (free_flips, mut kill_cands): (Vec<Vec<usize>>, Vec<DirectedFlip>) =
        if let Some((pf, core_flips)) =
            extract_core_destroy_target(ps, t0, t_target, ell_star, budget)
        {
            (pf, core_flips)
        } else {
            // Fallback: arbitrary quads in P_happy \ P_free
            let min_consec = if ell_star >= 5 { 4 } else { 1 };
            let (pf, ph) = extract_quad_block_pair(ps, t0, t_target, ell_star, min_consec, budget)
                .or_else(|| extract_quad_block_pair(ps, t0, t_target, ell_star, 1, budget))?;
            let fq: HashSet<[usize; 4]> = pf
                .iter()
                .flat_map(|s| s.iter().map(|&idx| sorted_quad(&ps.flips[idx])))
                .collect();
            let mut seen: HashSet<[usize; 4]> = HashSet::new();
            let mut kc = Vec::new();
            for step in &ph {
                for &fl_idx in step {
                    let fl = ps.flips[fl_idx];
                    let sq = sorted_quad(&fl);
                    if !fq.contains(&sq) && seen.insert(sq) {
                        kc.push(fl);
                    }
                }
            }
            (pf, kc)
        };

    if kill_cands.is_empty() {
        return None;
    }

    let mut free_quad_set: HashSet<[usize; 4]> = HashSet::new();
    let mut free_flips_list: Vec<DirectedFlip> = Vec::new();
    for step in &free_flips {
        for &fl_idx in step {
            let fl = ps.flips[fl_idx];
            if free_quad_set.insert(sorted_quad(&fl)) {
                free_flips_list.push(fl);
            }
        }
    }
    kill_cands.shuffle(rng);

    let raw0 = t0.to_raw_edges(ps);
    let raw1 = t_target.to_raw_edges(ps);
    let int_happy = t0.interior_happy_edges(t_target, ps);
    let raw_happy: Vec<[usize; 2]> = int_happy
        .iter()
        .map(|&e| {
            let (u, v) = ps.edges[e];
            [u, v]
        })
        .collect();

    let mut best_relaxed: Option<(PointSet, Triangulation, Triangulation)> = None;

    let mut test_moved_points = |cand_pts: Vec<Point>,
                                 q_kill: &DirectedFlip,
                                 rng: &mut R|
     -> Option<(PointSet, Triangulation, Triangulation)> {
        if check_general_position(&cand_pts).is_err() {
            return None;
        }
        // Must KILL q_kill!
        if is_empty_convex_quad(
            &cand_pts,
            q_kill.old_u,
            q_kill.old_v,
            q_kill.new_u,
            q_kill.new_v,
        ) {
            return None;
        }
        let broken_free = free_flips_list
            .iter()
            .filter(|fl| !is_empty_convex_quad(&cand_pts, fl.old_u, fl.old_v, fl.new_u, fl.new_v))
            .count();
        if broken_free > 1 {
            return None;
        }
        let new_ps = PointSet::new(cand_pts).ok()?;
        if !new_ps.is_non_convex() {
            return None;
        }
        // Strict tier: 0 broken P_free quads and exact T0/T_target intact
        if broken_free == 0 {
            if let (Ok(new_t0), Ok(new_t1)) = (
                Triangulation::from_raw_edges(&new_ps, &raw0),
                Triangulation::from_raw_edges(&new_ps, &raw1),
            ) {
                return Some((new_ps, new_t0, new_t1));
            }
        }
        // Relaxed local-repair tier: keep all interior happy edges intact and locally re-triangulate
        if best_relaxed.is_none() {
            if let (Some(nt0), Some(nt1)) = (
                repair_triangulation(&new_ps, &raw_happy, &raw0, rng),
                repair_triangulation(&new_ps, &raw_happy, &raw1, rng),
            ) {
                if nt0 != nt1 && !nt0.interior_happy_edges(&nt1, &new_ps).is_empty() {
                    best_relaxed = Some((new_ps, nt0, nt1));
                }
            }
        }
        None
    };

    for q_kill in kill_cands.iter().take(10) {
        let q_verts = [q_kill.old_u, q_kill.old_v, q_kill.new_u, q_kill.new_v];

        // Strategy D (25% priority roll): Add a NEW interior happy edge crossing Q_kill on SAME PointSet!
        if rng.gen_range(0..100) < 25 {
            let mut blockers: Vec<usize> = (0..ps.num_edges())
                .filter(|&e| {
                    !ps.is_hull_edge(e)
                        && !int_happy.contains(&e)
                        && !ps.flips_removing[e].is_empty()
                        && (ps.crosses(e, q_kill.old_edge) || ps.crosses(e, q_kill.new_edge))
                        && !int_happy.iter().any(|&h| ps.crosses(e, h))
                })
                .collect();
            blockers.shuffle(rng);
            for &h_new in blockers.iter().take(3) {
                let mut new_prio = raw_happy.clone();
                let (bu, bv) = ps.edges[h_new];
                new_prio.push([bu, bv]);
                if let (Some(nt0), Some(nt1)) = (
                    repair_triangulation(ps, &new_prio, &raw0, rng),
                    repair_triangulation(ps, &new_prio, &raw1, rng),
                ) {
                    if nt0 != nt1 && nt0.has_edge(h_new) && nt1.has_edge(h_new) {
                        return Some((ps.clone(), nt0, nt1));
                    }
                }
            }
        }

        // Strategy A1: Push 1 corner of Q_kill across its opposite diagonal (making Q_kill non-convex!)
        let corners_and_opp = [
            (q_kill.old_u, q_kill.new_u, q_kill.new_v),
            (q_kill.old_v, q_kill.new_u, q_kill.new_v),
            (q_kill.new_u, q_kill.old_u, q_kill.old_v),
            (q_kill.new_v, q_kill.old_u, q_kill.old_v),
        ];
        for &(corner, d1, d2) in &corners_and_opp {
            let mid_x = (ps.points[d1].x + ps.points[d2].x) / 2;
            let mid_y = (ps.points[d1].y + ps.points[d2].y) / 2;
            let vx = mid_x - ps.points[corner].x;
            let vy = mid_y - ps.points[corner].y;
            for &(num, den) in &[(11i64, 10i64), (5, 4), (3, 2), (2, 1)] {
                let mut cand = ps.points.clone();
                cand[corner] = Point::new(
                    ps.points[corner].x + (vx * num) / den + rng.gen_range(-5..=5),
                    ps.points[corner].y + (vy * num) / den + rng.gen_range(-5..=5),
                );
                if let Some(res) = test_moved_points(cand, q_kill, rng) {
                    return Some(res);
                }
            }
        }

        // Strategy A2 (Multi-vertex bend/pinch #29): move corner + both opposite diagonal endpoints together
        // so the opposite diagonal bends toward the corner, breaking convexity with smaller individual moves!
        for &(corner, d1, d2) in &corners_and_opp {
            let mid_x = (ps.points[d1].x + ps.points[d2].x) / 2;
            let mid_y = (ps.points[d1].y + ps.points[d2].y) / 2;
            let vx = mid_x - ps.points[corner].x;
            let vy = mid_y - ps.points[corner].y;
            for &(c_num, d_num, den) in &[(6i64, 5i64, 10i64), (7, 6, 10), (8, 5, 10)] {
                let mut cand = ps.points.clone();
                cand[corner] = Point::new(
                    ps.points[corner].x + (vx * c_num) / den + rng.gen_range(-4..=4),
                    ps.points[corner].y + (vy * c_num) / den + rng.gen_range(-4..=4),
                );
                cand[d1] = Point::new(
                    ps.points[d1].x - (vx * d_num) / den + rng.gen_range(-4..=4),
                    ps.points[d1].y - (vy * d_num) / den + rng.gen_range(-4..=4),
                );
                cand[d2] = Point::new(
                    ps.points[d2].x - (vx * d_num) / den + rng.gen_range(-4..=4),
                    ps.points[d2].y - (vy * d_num) / den + rng.gen_range(-4..=4),
                );
                if let Some(res) = test_moved_points(cand, q_kill, rng) {
                    return Some(res);
                }
            }
        }

        // Strategy B: Pull a nearby vertex w ∉ Q_kill into the centroid of Q_kill (making Q_kill non-empty!)
        let cx = (ps.points[q_verts[0]].x
            + ps.points[q_verts[1]].x
            + ps.points[q_verts[2]].x
            + ps.points[q_verts[3]].x)
            / 4;
        let cy = (ps.points[q_verts[0]].y
            + ps.points[q_verts[1]].y
            + ps.points[q_verts[2]].y
            + ps.points[q_verts[3]].y)
            / 4;
        let mut others: Vec<(i128, usize)> = (0..ps.n)
            .filter(|w| !q_verts.contains(w))
            .map(|w| {
                let dx = (ps.points[w].x - cx) as i128;
                let dy = (ps.points[w].y - cy) as i128;
                (dx * dx + dy * dy, w)
            })
            .collect();
        others.sort_by_key(|x| x.0);
        for &(_, w) in others.iter().take(4) {
            for _ in 0..3 {
                let mut cand = ps.points.clone();
                cand[w] = Point::new(cx + rng.gen_range(-15..=15), cy + rng.gen_range(-15..=15));
                if let Some(res) = test_moved_points(cand, q_kill, rng) {
                    return Some(res);
                }
            }
        }

        // Strategy C: If ps.n < n_max, insert a new blocker point inside Q_kill (outside all quads of P_free)
        if ps.n < n_max {
            let tris0 = ps.extract_triangles(t0);
            let tris1 = ps.extract_triangles(t_target);
            for _ in 0..6 {
                let p_new = Point::new(cx + rng.gen_range(-20..=20), cy + rng.gen_range(-20..=20));
                let mut cand_pts = ps.points.clone();
                cand_pts.push(p_new);
                let new_v = ps.n;
                if check_general_position(&cand_pts).is_err() {
                    continue;
                }
                if is_empty_convex_quad(
                    &cand_pts,
                    q_kill.old_u,
                    q_kill.old_v,
                    q_kill.new_u,
                    q_kill.new_v,
                ) {
                    continue;
                }
                if free_flips_list.iter().any(|fl| {
                    !is_empty_convex_quad(&cand_pts, fl.old_u, fl.old_v, fl.new_u, fl.new_v)
                }) {
                    continue;
                }
                let Some(&[a, b, c]) = tris0
                    .iter()
                    .find(|&&[x, y, z]| point_in_or_on_triangle(&cand_pts, x, y, z, new_v))
                else {
                    continue;
                };
                let Some(&[d, e, f]) = tris1
                    .iter()
                    .find(|&&[x, y, z]| point_in_or_on_triangle(&cand_pts, x, y, z, new_v))
                else {
                    continue;
                };
                if let Ok(new_ps) = PointSet::new(cand_pts) {
                    let mut r0 = raw0.clone();
                    r0.push([a, new_v]);
                    r0.push([b, new_v]);
                    r0.push([c, new_v]);
                    let mut r1 = raw1.clone();
                    r1.push([d, new_v]);
                    r1.push([e, new_v]);
                    r1.push([f, new_v]);
                    if let (Ok(nt0), Ok(nt1)) = (
                        Triangulation::from_raw_edges(&new_ps, &r0),
                        Triangulation::from_raw_edges(&new_ps, &r1),
                    ) {
                        return Some((new_ps, nt0, nt1));
                    }
                }
            }
        }
    }

    best_relaxed
}

/// Helper: greedily select a maximal/weighted triangle-disjoint subset of `scored_flips`
/// (descending score).
fn select_disjoint_parallel_flips(
    ps: &PointSet,
    scored_flips: &[(i64, usize)],
    max_flips: usize,
) -> Vec<usize> {
    let mut chosen = Vec::new();
    let mut used_tris: HashSet<[usize; 3]> = HashSet::new();
    for &(_, fl_idx) in scored_flips {
        if chosen.len() >= max_flips {
            break;
        }
        let fl = ps.flips[fl_idx];
        if !used_tris.contains(&fl.triangles[0]) && !used_tris.contains(&fl.triangles[1]) {
            used_tris.insert(fl.triangles[0]);
            used_tris.insert(fl.triangles[1]);
            chosen.push(fl_idx);
        }
    }
    chosen
}

/// Constructive "Break-Cross-Restore" Path Generator (#28 Item 4):
/// Directly synthesizes a valid length-`L` (`L` in `5..=10`) parallel flip path `T_0 -> ... -> T_L` that:
/// 1. Picks 1..=3 flippable interior edges `H ⊂ T_0` and breaks ALL of them at Round 0.
/// 2. In rounds `1 ..= expand_rounds`, biases parallel flips toward edges that **cross `H`** and
///    span across `H` without restoring `H` (keeping `chi(h, T_i) < 2^(remaining)` so restoration stays feasible).
/// 3. In the restoration tail, greedily executes parallel flips minimizing `∑_{h ∈ H} chi(h, T)` until
///    every `h ∈ H` is restored in `T_L`!
/// Returns `(T_0, T_L, states, step_flips)` verified by `verify_parallel_path`, with `L >= 5` and
/// every `h ∈ H` broken for at least 4 consecutive intermediate states!
pub fn sample_break_cross_restore(
    ps: &PointSet,
    target_ell: usize,
    rng: &mut impl Rng,
) -> Option<(Triangulation, Triangulation, Vec<Triangulation>, Vec<Vec<usize>>)> {
    let target_ell = target_ell.clamp(5, 11);
    let t0 = random_triangulation(ps, rng);
    let cands0 = valid_unit_flips_in(ps, &t0, None);
    if cands0.is_empty() {
        return None;
    }

    // Score Round-0 flips preferring high-crossing interior edges (wall-like diagonals)
    let mut r0_scored: Vec<(i64, usize)> = cands0
        .iter()
        .map(|&fl_idx| {
            let fl = ps.flips[fl_idx];
            let deg = ps.crossings[fl.old_edge].len() as i64;
            (deg * 3 + rng.gen_range(-4..=4), fl_idx)
        })
        .collect();
    r0_scored.sort_by(|a, b| b.0.cmp(&a.0));

    let want_h = rng.gen_range(1..=3);
    let break_flips = select_disjoint_parallel_flips(ps, &r0_scored, want_h);
    if break_flips.is_empty() {
        return None;
    }
    let broken_h: Vec<usize> = break_flips
        .iter()
        .map(|&fl_idx| ps.flips[fl_idx].old_edge)
        .collect();

    // Optionally add extra unrelated triangle-disjoint flips at Round 0
    let mut r0_all = break_flips.clone();
    let mut used0: HashSet<[usize; 3]> = HashSet::new();
    for &fl_idx in &r0_all {
        used0.insert(ps.flips[fl_idx].triangles[0]);
        used0.insert(ps.flips[fl_idx].triangles[1]);
    }
    for &(_, fl_idx) in &r0_scored {
        if r0_all.contains(&fl_idx) {
            continue;
        }
        let fl = ps.flips[fl_idx];
        if !used0.contains(&fl.triangles[0])
            && !used0.contains(&fl.triangles[1])
            && rng.gen_bool(0.5)
        {
            used0.insert(fl.triangles[0]);
            used0.insert(fl.triangles[1]);
            r0_all.push(fl_idx);
        }
    }

    let t1 = apply_parallel_flip(ps, &t0, &r0_all).ok()?;
    let mut states = vec![t0.clone(), t1];
    let mut step_flips = vec![r0_all];

    let expand_until = target_ell.saturating_sub(2).max(4);
    let mut prev_removed: HashSet<usize> = step_flips[0]
        .iter()
        .map(|&fl_idx| ps.flips[fl_idx].old_edge)
        .collect();

    // Expansion rounds: keep H broken, maximize crossing/spanning activity across H
    for step in 1..expand_until {
        let cur = states.last().unwrap();
        let cands = valid_unit_flips_in(ps, cur, None);
        if cands.is_empty() {
            break;
        }
        let rem_rounds = target_ell.saturating_sub(step);
        let max_chi_allowed: usize = if rem_rounds >= 5 { 15 } else { (1usize << (rem_rounds - 1)).saturating_sub(1).max(1) };

        let mut scored: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            // Never restore any h in broken_h during expansion rounds!
            if broken_h.contains(&fl.new_edge) {
                continue;
            }
            let crosses_new = broken_h.iter().filter(|&&h| ps.crosses(fl.new_edge, h)).count() as i64;
            let crosses_old = broken_h.iter().filter(|&&h| ps.crosses(fl.old_edge, h)).count() as i64;
            // Respect crossing budget so H remains restorable within remaining rounds
            if crosses_new > crosses_old {
                let would_exceed = broken_h.iter().any(|&h| {
                    ps.crosses(fl.new_edge, h) && ps.crossing_count(h, cur) + 1 > max_chi_allowed
                });
                if would_exceed {
                    continue;
                }
            }
            let undo_pen = if prev_removed.contains(&fl.new_edge) { -25 } else { 0 };
            let span_bonus = if crosses_new > 0 { 20 * crosses_new } else { 0 }
                + if crosses_old > 0 && crosses_new > 0 { 15 } else { 0 };
            let sc = span_bonus + undo_pen + rng.gen_range(-6..=10);
            scored.push((sc, fl_idx));
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0));
        let fls = select_disjoint_parallel_flips(ps, &scored, rng.gen_range(2..=5));
        if fls.is_empty() {
            break;
        }
        let next = apply_parallel_flip(ps, cur, &fls).ok()?;
        prev_removed = fls.iter().map(|&idx| ps.flips[idx].old_edge).collect();
        states.push(next);
        step_flips.push(fls);
    }

    // Restoration tail (up to 4 rounds): greedily reduce total crossings of broken_h until all restored
    for _tail in 0..4 {
        let cur = states.last().unwrap();
        if broken_h.iter().all(|&h| cur.has_edge(h)) {
            break;
        }
        let cands = valid_unit_flips_in(ps, cur, None);
        let mut scored: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            // Never break an already-restored h in broken_h!
            if broken_h.contains(&fl.old_edge) {
                continue;
            }
            let restores_h = broken_h.contains(&fl.new_edge);
            let old_cross = broken_h
                .iter()
                .filter(|&&h| !cur.has_edge(h) && ps.crosses(fl.old_edge, h))
                .count() as i64;
            let new_cross = broken_h
                .iter()
                .filter(|&&h| !cur.has_edge(h) && ps.crosses(fl.new_edge, h))
                .count() as i64;
            let delta = old_cross - new_cross; // positive = removes crossings of H!
            let sc = if restores_h {
                1000
            } else if delta > 0 {
                100 * delta + rng.gen_range(0..=5)
            } else if delta == 0 {
                rng.gen_range(-2..=8)
            } else {
                -50
            };
            if sc > 0 {
                scored.push((sc, fl_idx));
            }
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0));
        let fls = select_disjoint_parallel_flips(ps, &scored, 6);
        if fls.is_empty() {
            return None;
        }
        let next = apply_parallel_flip(ps, cur, &fls).ok()?;
        states.push(next);
        step_flips.push(fls);
    }

    let t_target = states.last().unwrap().clone();
    let actual_ell = step_flips.len();
    if actual_ell < 5 || t_target == t0 {
        return None;
    }
    if !broken_h.iter().all(|&h| t_target.has_edge(h)) {
        return None;
    }
    // Confirm at least one h in broken_h stayed broken for >= 4 consecutive states
    let max_consec = broken_h
        .iter()
        .map(|&h| {
            let mut best = 0usize;
            let mut run = 0usize;
            for st in &states {
                if !st.has_edge(h) {
                    run += 1;
                    best = best.max(run);
                } else {
                    run = 0;
                }
            }
            best
        })
        .max()
        .unwrap_or(0);
    if max_consec < 4 {
        return None;
    }
    verify_parallel_path(ps, &states, &step_flips, &t0, &t_target, false).ok()?;
    Some((t0, t_target, states, step_flips))
}

#[derive(Debug, Clone)]
pub struct ConstructConfig {
    pub n_min: usize,
    pub n_max: usize,
    pub ell_min: usize,
    pub ell_max: usize,
    pub trials: usize,
    pub max_secs: Option<u64>,
    pub seed: u64,
    pub artifacts_dir: PathBuf,
    pub near_miss_out: Option<PathBuf>,
    pub top_k: usize,
    pub stop_on_first: bool,
    pub budget: SolveBudget,
}

/// Constructive "Break-Cross-Restore" search runner (#28 Item 4):
/// Synthesizes valid length-`L` paths `P_free` breaking interior happy edges for `>= 4` consecutive
/// rounds, tests `SAT_happy(L)` in ONE SAT call (instant CE if UNSAT!), and scores hits by exact
/// `crit_nontriv` and UNSAT-core hitlist `|Core|`!
pub fn run_construct(cfg: &ConstructConfig) -> Result<SearchSummary, String> {
    let start = Instant::now();
    let found_flag = AtomicBool::new(false);
    let evaluated = AtomicUsize::new(0);
    let checked = AtomicUsize::new(0);
    let core_hits = AtomicUsize::new(0);
    let crit_hits = AtomicUsize::new(0);
    let unent_hits = AtomicUsize::new(0);
    let budget_hits = AtomicUsize::new(0);
    let cex_count = AtomicUsize::new(0);
    let ell_hist_atomic: Vec<AtomicUsize> = (0..17).map(|_| AtomicUsize::new(0)).collect();
    let witnesses: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let seen_fps: Mutex<HashSet<u64>> = Mutex::new(HashSet::new());
    let top_archive: Mutex<Vec<ScoredCandidate>> = Mutex::new(Vec::new());

    let time_expired = || -> bool {
        cfg.max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    let chunk_size = 256usize;
    let mut offset = 0usize;
    while offset < cfg.trials {
        if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
            break;
        }
        let end = (offset + chunk_size).min(cfg.trials);
        (offset..end).into_par_iter().for_each(|trial_idx| {
            if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
                return;
            }
            let mut rng = StdRng::seed_from_u64(
                cfg.seed
                    .wrapping_add((trial_idx as u64).wrapping_mul(0x9E3779B97F4A7C15)),
            );
            let n = if cfg.n_min == cfg.n_max {
                cfg.n_min
            } else {
                rng.gen_range(cfg.n_min..=cfg.n_max)
            };
            let target_ell = if cfg.ell_min == cfg.ell_max {
                cfg.ell_min
            } else {
                rng.gen_range(cfg.ell_min..=cfg.ell_max)
            };
            let ps = sample_structured_point_set(n, &mut rng);
            let Some((t0, t1, _states, free_flips)) =
                sample_break_cross_restore(&ps, target_ell, &mut rng)
            else {
                return;
            };
            let actual_ell = free_flips.len();
            evaluated.fetch_add(1, Ordering::Relaxed);
            ell_hist_atomic[actual_ell.min(16)].fetch_add(1, Ordering::Relaxed);

            // Fast 1-SAT-call test: SAT_happy(actual_ell)!
            let cnf_h = build_search_cnf(&ps, &t0, &t1, actual_ell, true);
            match solve_cnf(&ps, &t0, &t1, &cnf_h, &[], cfg.budget) {
                Ok(SatOutcome::Unsat { .. }) => {
                    // POTENTIAL COUNTEREXAMPLE! Run full exact evaluate_instance (which confirms on Cert CNF)!
                    let exact_opts = EvalOptions {
                        max_ell: actual_ell,
                        min_ell_for_happy_check: 5,
                        probe_happy_affinity: true,
                        probe_core_and_crit: true,
                        include_witness: true,
                        budget: SolveBudget::UNLIMITED,
                    };
                    if let Ok(rep) = evaluate_instance(&ps, &t0, &t1, exact_opts) {
                        if rep.is_counterexample {
                            cex_count.fetch_add(1, Ordering::Relaxed);
                            if let Ok(p) = freeze_witness(
                                &cfg.artifacts_dir,
                                "c2",
                                &ps,
                                &t0,
                                &t1,
                                &rep,
                            ) {
                                witnesses.lock().unwrap().push(p.display().to_string());
                            }
                            if cfg.stop_on_first {
                                found_flag.store(true, Ordering::Relaxed);
                            }
                        }
                    }
                }
                Ok(SatOutcome::Sat {
                    step_flips: happy_flips,
                    ..
                }) => {
                    checked.fetch_add(1, Ordering::Relaxed);
                    // Check UNSAT-Core hitlist directly against our constructed P_free!
                    let core_res = compute_unsat_core_hitlist(
                        &ps,
                        &t0,
                        &t1,
                        actual_ell,
                        &free_flips,
                        cfg.budget,
                    );
                    let has_core = matches!(core_res, CoreHitlist::Core { .. });
                    let cg = if has_core {
                        Some(compute_critical_gap_quads(
                            &ps,
                            &t0,
                            &t1,
                            actual_ell,
                            &happy_flips,
                            cfg.budget,
                        ))
                    } else {
                        None
                    };
                    if has_core {
                        core_hits.fetch_add(1, Ordering::Relaxed);
                        let has_crit_nt = cg
                            .as_ref()
                            .map_or(false, |c| !c.crit_nontriv_flips.is_empty());
                        let has_unent = cg
                            .as_ref()
                            .map_or(false, |c| !c.crit_unentailed_flips.is_empty());
                        if has_crit_nt {
                            crit_hits.fetch_add(1, Ordering::Relaxed);
                        }
                        if has_unent {
                            unent_hits.fetch_add(1, Ordering::Relaxed);
                        }
                        // Only run full exact eval for archive if core is small (<= 4) or has crit_nt/unent
                        let small_core = matches!(core_res, CoreHitlist::Core { ref core_flips, .. } if core_flips.len() <= 4);
                        if has_unent || has_crit_nt || small_core {
                            let fp = instance_fingerprint(&ps, &t0, &t1);
                            let is_new = seen_fps.lock().unwrap().insert(fp);
                            if is_new {
                                let opts = EvalOptions {
                                    max_ell: actual_ell,
                                    min_ell_for_happy_check: 5,
                                    probe_happy_affinity: true,
                                    probe_core_and_crit: true,
                                    include_witness: false,
                                    budget: cfg.budget,
                                };
                                if let Ok(rep) = evaluate_instance(&ps, &t0, &t1, opts) {
                                    if rep.is_counterexample {
                                        cex_count.fetch_add(1, Ordering::Relaxed);
                                        if let Ok(p) = freeze_witness(
                                            &cfg.artifacts_dir,
                                            "c2",
                                            &ps,
                                            &t0,
                                            &t1,
                                            &rep,
                                        ) {
                                            witnesses.lock().unwrap().push(p.display().to_string());
                                        }
                                        if cfg.stop_on_first {
                                            found_flag.store(true, Ordering::Relaxed);
                                        }
                                    }
                                    let fit = compute_fitness(&rep);
                                    if fit > 1500.0 {
                                        let mut arch = top_archive.lock().unwrap();
                                        if arch.len() < cfg.top_k * 2
                                            || fit > arch.last().map(|x| x.fitness).unwrap_or(-1e9)
                                        {
                                            arch.push(ScoredCandidate {
                                                fitness: fit,
                                                instance: InstanceJson::from_parts(
                                                    format!("bcr_n{}_L{}_{}", n, actual_ell, trial_idx),
                                                    &ps,
                                                    &t0,
                                                    &t1,
                                                ),
                                                report: rep,
                                            });
                                            arch.sort_by(|a, b| b.fitness.total_cmp(&a.fitness));
                                            arch.truncate(cfg.top_k);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Ok(SatOutcome::BudgetExceeded { .. }) | Err(_) => {
                    budget_hits.fetch_add(1, Ordering::Relaxed);
                }
            }
        });
        offset = end;
        if offset % 8192 == 0 {
            let ev = evaluated.load(Ordering::Relaxed);
            let dt = start.elapsed().as_secs_f64();
            println!(
                "[construct {:>5.1}s] valid_paths={} ({:.0}/s) core_hits={} crit_nt={} crit_unent={} cex={}",
                dt,
                ev,
                (ev as f64) / dt.max(0.001),
                core_hits.load(Ordering::Relaxed),
                crit_hits.load(Ordering::Relaxed),
                unent_hits.load(Ordering::Relaxed),
                cex_count.load(Ordering::Relaxed)
            );
        }
    }

    let arch = top_archive.into_inner().unwrap();
    let top_fitness = arch.first().map(|x| x.fitness).unwrap_or(0.0);
    if let Some(ref out_path) = cfg.near_miss_out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let json = serde_json::to_string_pretty(&arch).map_err(|e| e.to_string())?;
        fs::write(out_path, json).map_err(|e| e.to_string())?;
    }

    let ell_hist: Vec<usize> = ell_hist_atomic.into_iter().map(|a| a.into_inner()).collect();
    println!(
        "  [construct final] core_hits={} crit_nontriv_hits={} crit_unentailed_hits={}",
        core_hits.load(Ordering::Relaxed),
        crit_hits.load(Ordering::Relaxed),
        unent_hits.load(Ordering::Relaxed)
    );
    Ok(SearchSummary {
        evaluated: evaluated.load(Ordering::Relaxed),
        nontrivial_checked: checked.load(Ordering::Relaxed),
        natural_breaks_happy: evaluated.load(Ordering::Relaxed),
        can_force_happy_break: core_hits.load(Ordering::Relaxed),
        can_force_long_happy_break: crit_hits.load(Ordering::Relaxed),
        budget_exceeded: budget_hits.load(Ordering::Relaxed),
        counterexamples_found: cex_count.load(Ordering::Relaxed),
        witness_paths: witnesses.into_inner().unwrap(),
        ell_hist,
        top_fitness,
        elapsed_secs: start.elapsed().as_secs_f64(),
    })
}

/// Exact structural metadata for a synthesized Double-Pivot Detachment / Staggered-Wave path.
#[derive(Debug, Clone)]
pub struct DpdPath {
    pub t0: Triangulation,
    pub t_target: Triangulation,
    pub states: Vec<Triangulation>,
    pub step_flips: Vec<Vec<usize>>,
    pub chi_max: usize,
    pub has_reflex_unlock: bool,
    pub fully_detached: bool,
    pub is_staggered: bool,
    pub max_consec: usize,
}

/// Count how many boundary edges `eb ∈ {ua, va, ub, vb}` of `Q_0 = (u,b,v,a)` are strictly
/// reflex-blocked in `T_0` (`!t0_flippable[eb]`) YET become flippable across `uv` in `T_1 = (T_0 \ {uv}) ∪ {ab}`.
fn count_reflex_unlocks(
    ps: &PointSet,
    t0: &Triangulation,
    t0_flippable: &[bool],
    fl0_idx: usize,
) -> usize {
    let fl0 = ps.flips[fl0_idx];
    let bnds = [
        ps.edge_idx(fl0.old_u, fl0.new_u),
        ps.edge_idx(fl0.old_v, fl0.new_u),
        ps.edge_idx(fl0.old_u, fl0.new_v),
        ps.edge_idx(fl0.old_v, fl0.new_v),
    ];
    let in_t1 = |e: usize| -> bool { e == fl0.new_edge || (e != fl0.old_edge && t0.has_edge(e)) };
    let mut unlocks = 0usize;
    for eb in bnds {
        if ps.is_hull_edge(eb) || t0_flippable[eb] {
            continue;
        }
        let unlocked = ps.flips_removing[eb].iter().any(|&fl1_idx| {
            let fl1 = ps.flips[fl1_idx];
            ps.crosses(fl1.new_edge, fl0.old_edge)
                && in_t1(ps.edge_idx(fl1.old_u, fl1.new_u))
                && in_t1(ps.edge_idx(fl1.old_v, fl1.new_u))
                && in_t1(ps.edge_idx(fl1.old_u, fl1.new_v))
                && in_t1(ps.edge_idx(fl1.old_v, fl1.new_v))
        });
        if unlocked {
            unlocks += 1;
        }
    }
    unlocks
}

/// Campaign 3 **Double-Pivot Detachment (DPD) & Staggered Multi-Happy Wave** Path Constructor
/// (`artifacts/ell5_analysis.md` §4, Board #44):
/// - Synthesizes valid length-`L` (`6..=11`) paths with **`consec >= 5`** (Theorem C threshold!).
/// - **DPD mode (~75%):**
///   - Round 0: Reflex-unlock break `uv -> ab` on `Q_0` (preferring anchored reflex-sleeve core or >=1 reflex-unlocked boundary edge).
///   - Round 1: Double-sided boundary entry driving **C-ZigZag `chi_2 = 3`** (`ua -> bx, vb -> ay`).
///   - Round 2: Simultaneous middle zig-zag swap `ab -> xy` + outer boundary entries driving **`chi_3 >= 4`** (`4..7`).
///   - Round `3..expand_until`: Detach `{a, b}` from the crossing sleeve while respecting Theorem 1's `chi <= 2^(rem) - 1` and preventing premature collapse to `chi = 1`.
///   - Restoration tail: Drop `{a, b}`-incident crossing edges first and strongly prefer fully detached restoration `cd -> uv` with **`{c, d} ∩ {a, b} == ∅`** (forbidding restoration before 5 consecutive absent states!).
/// - **Staggered Multi-Happy Wave mode (~25%, `n >= 10`, `L >= 7`):**
///   - Breaks `h_1` at Round 0 and nearby `h_2 ∈ T_0 ∩ T_1` at Round 1, expands both sleeves in parallel across rounds `2..expand_until`, and restores both with `consec >= 5`.
pub fn sample_dpd_path(
    ps: &PointSet,
    anchor_edges: Option<&[usize]>,
    target_ell: usize,
    rng: &mut impl Rng,
) -> Option<DpdPath> {
    let target_ell = target_ell.clamp(6, 14);
    let max_par = (ps.n / 3).clamp(6, 12);
    let t0 = if let Some(anchors) = anchor_edges {
        if !anchors.is_empty() {
            random_triangulation_with_forced(ps, anchors, rng).ok()?
        } else {
            random_triangulation(ps, rng)
        }
    } else {
        random_triangulation(ps, rng)
    };

    let cands0 = valid_unit_flips_in(ps, &t0, None);
    if cands0.is_empty() {
        return None;
    }

    let mut t0_flippable = vec![false; ps.num_edges()];
    for &fl_idx in &cands0 {
        t0_flippable[ps.flips[fl_idx].old_edge] = true;
    }

    let staggered = ps.n >= 10 && target_ell >= 7 && rng.gen_bool(0.25);
    let anchor_h1 = anchor_edges.and_then(|a| a.first().copied());

    // Score Round-0 flips strongly prioritizing reflex-unlock starts & high crossing degree
    let mut r0_scored: Vec<(i64, usize, usize)> = cands0
        .iter()
        .map(|&fl_idx| {
            let fl = ps.flips[fl_idx];
            let unlocks = count_reflex_unlocks(ps, &t0, &t0_flippable, fl_idx);
            let anchor_bonus = if anchor_h1 == Some(fl.old_edge) { 260 } else { 0 };
            let deg = ps.crossings[fl.old_edge].len() as i64;
            let sc = anchor_bonus + (unlocks as i64) * 95 + deg * 3 + rng.gen_range(-6..=6);
            (sc, unlocks, fl_idx)
        })
        .collect();
    r0_scored.sort_by(|a, b| b.0.cmp(&a.0));

    let pick_cap = if anchor_h1.is_some() {
        1
    } else {
        r0_scored.len().min(3)
    };
    let (_, primary_unlocks, fl0_primary_idx) = r0_scored[rng.gen_range(0..pick_cap)];
    let fl0_primary = ps.flips[fl0_primary_idx];
    let h1 = fl0_primary.old_edge;
    let ab_edge = fl0_primary.new_edge;
    let orig_pivots = [fl0_primary.new_u, fl0_primary.new_v];
    let has_reflex_unlock = primary_unlocks > 0;
    let q0_bnds = [
        ps.edge_idx(fl0_primary.old_u, fl0_primary.new_u),
        ps.edge_idx(fl0_primary.old_v, fl0_primary.new_u),
        ps.edge_idx(fl0_primary.old_u, fl0_primary.new_v),
        ps.edge_idx(fl0_primary.old_v, fl0_primary.new_v),
    ];

    // Track (happy_edge_idx, break_round, [pivot_a, pivot_b])
    let mut broken_h: Vec<(usize, usize, [usize; 2])> = vec![(h1, 0, orig_pivots)];
    let mut r0_all = vec![fl0_primary_idx];
    let mut used0: HashSet<[usize; 3]> = HashSet::new();
    used0.insert(fl0_primary.triangles[0]);
    used0.insert(fl0_primary.triangles[1]);

    // In non-staggered mode, optionally break 1 extra disjoint high-crossing happy edge at Round 0 (30%)
    if !staggered && rng.gen_bool(0.30) {
        for &(_, _, fl_idx) in &r0_scored {
            if fl_idx == fl0_primary_idx {
                continue;
            }
            let fl = ps.flips[fl_idx];
            if !used0.contains(&fl.triangles[0]) && !used0.contains(&fl.triangles[1]) {
                used0.insert(fl.triangles[0]);
                used0.insert(fl.triangles[1]);
                r0_all.push(fl_idx);
                broken_h.push((fl.old_edge, 0, [fl.new_u, fl.new_v]));
                break;
            }
        }
    }

    // Add a few unrelated disjoint Round-0 flips (keeping Q0 boundary edges untouched so Round 1 enters them!)
    let mut q0_bnd_mask = [false; 4];
    for i in 0..4 {
        q0_bnd_mask[i] = !t0_flippable[q0_bnds[i]];
    }
    for &(_, _, fl_idx) in &r0_scored {
        if r0_all.contains(&fl_idx) {
            continue;
        }
        let fl = ps.flips[fl_idx];
        if q0_bnds.contains(&fl.old_edge) {
            continue;
        }
        // Leave room in staggered mode for h2 to be broken in Round 1
        if staggered && r0_all.len() >= 2 {
            break;
        }
        if !used0.contains(&fl.triangles[0])
            && !used0.contains(&fl.triangles[1])
            && rng.gen_bool(0.40)
        {
            used0.insert(fl.triangles[0]);
            used0.insert(fl.triangles[1]);
            r0_all.push(fl_idx);
        }
    }

    let t1 = apply_parallel_flip(ps, &t0, &r0_all).ok()?;
    let mut states = vec![t0.clone(), t1];
    let mut step_flips = vec![r0_all];
    let mut chi_max = ps.crossing_count(h1, states.last().unwrap());
    let mut prev_removed: HashSet<usize> = step_flips[0]
        .iter()
        .map(|&fl_idx| ps.flips[fl_idx].old_edge)
        .collect();

    let touches_pivots = |e: usize, piv: [usize; 2]| -> bool {
        let (u, v) = ps.edges[e];
        u == piv[0] || u == piv[1] || v == piv[0] || v == piv[1]
    };

    // ---------------- Round 1 (step = 1): C-ZigZag chi_2 = 3 (+ staggered h_2 break) ----------------
    let mut actual_staggered = false;
    {
        let cur = states.last().unwrap();
        let cands1 = valid_unit_flips_in(ps, cur, None);
        if cands1.is_empty() {
            return None;
        }
        let mut r1_chosen: Vec<usize> = Vec::new();
        let mut used1: HashSet<[usize; 3]> = HashSet::new();

        // 1A: First pick primary sleeve entries into Q0 driving chi_2 = 3 in C-ZigZag form!
        let mut entries_h1: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands1 {
            let fl = ps.flips[fl_idx];
            if broken_h.iter().any(|&(h, _, _)| fl.new_edge == h) {
                continue;
            }
            if !ps.crosses(fl.old_edge, h1) && ps.crosses(fl.new_edge, h1) {
                let was_reflex_blocked = q0_bnds
                    .iter()
                    .position(|&b| b == fl.old_edge)
                    .map_or(false, |idx| q0_bnd_mask[idx]);
                let sc = if was_reflex_blocked { 340 } else { 220 } + rng.gen_range(-8..=8);
                entries_h1.push((sc, fl_idx));
            }
        }
        entries_h1.sort_by(|a, b| b.0.cmp(&a.0));

        if let Some(&(_, first_e)) = entries_h1.first() {
            let fl1 = ps.flips[first_e];
            used1.insert(fl1.triangles[0]);
            used1.insert(fl1.triangles[1]);
            r1_chosen.push(first_e);

            // Second sleeve entry: strongly prefer C-ZigZag (opposite pivot & opposite endpoint of uv!)
            let mut best_second: Option<(i64, usize)> = None;
            for &(base_sc, fl_idx) in entries_h1.iter().skip(1) {
                let fl2 = ps.flips[fl_idx];
                if used1.contains(&fl2.triangles[0]) || used1.contains(&fl2.triangles[1]) {
                    continue;
                }
                let shares_old_v = fl2.old_u == fl1.old_u
                    || fl2.old_u == fl1.old_v
                    || fl2.old_v == fl1.old_u
                    || fl2.old_v == fl1.old_v;
                // Disjoint old endpoints (e.g. ua and vb) => exact C-ZigZag (bx, ab, ay)!
                let zz_bonus = if !shares_old_v { 220 } else { 0 };
                let sc = base_sc + zz_bonus;
                if best_second.map_or(true, |(bs, _)| sc > bs) {
                    best_second = Some((sc, fl_idx));
                }
            }
            if let Some((_, sec_e)) = best_second {
                let fl2 = ps.flips[sec_e];
                used1.insert(fl2.triangles[0]);
                used1.insert(fl2.triangles[1]);
                r1_chosen.push(sec_e);
            }
        }

        // 1B: In staggered mode, break a second happy edge h2 ∈ T0 ∩ T1 at Round 1!
        if staggered {
            let q0_verts = [
                fl0_primary.old_u,
                fl0_primary.old_v,
                fl0_primary.new_u,
                fl0_primary.new_v,
            ];
            let mut h2_cands: Vec<(i64, usize)> = Vec::new();
            for &fl_idx in &cands1 {
                let fl = ps.flips[fl_idx];
                if used1.contains(&fl.triangles[0]) || used1.contains(&fl.triangles[1]) {
                    continue;
                }
                if !t0.has_edge(fl.old_edge)
                    || broken_h.iter().any(|&(h, _, _)| h == fl.old_edge || h == fl.new_edge)
                {
                    continue;
                }
                let near_q0 = q0_verts.contains(&fl.old_u)
                    || q0_verts.contains(&fl.old_v)
                    || q0_verts.contains(&fl.new_u)
                    || q0_verts.contains(&fl.new_v);
                let deg = ps.crossings[fl.old_edge].len() as i64;
                let sc = (if near_q0 { 120 } else { 0 }) + deg * 4 + rng.gen_range(-5..=5);
                h2_cands.push((sc, fl_idx));
            }
            h2_cands.sort_by(|a, b| b.0.cmp(&a.0));
            if let Some(&(_, fl_h2_idx)) = h2_cands.first() {
                let fl_h2 = ps.flips[fl_h2_idx];
                used1.insert(fl_h2.triangles[0]);
                used1.insert(fl_h2.triangles[1]);
                r1_chosen.push(fl_h2_idx);
                broken_h.push((fl_h2.old_edge, 1, [fl_h2.new_u, fl_h2.new_v]));
                actual_staggered = true;
            }
        }

        // 1C: Fill remaining disjoint slots in Round 1 pushing outer wings AWAY from T0 so ell* stays >= 6!
        let mut extra1: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands1 {
            let fl = ps.flips[fl_idx];
            if used1.contains(&fl.triangles[0]) || used1.contains(&fl.triangles[1]) {
                continue;
            }
            if broken_h.iter().any(|&(h, _, _)| fl.new_edge == h) {
                continue;
            }
            let crosses_other = broken_h
                .iter()
                .skip(1)
                .filter(|&&(h, _, _)| !ps.crosses(fl.old_edge, h) && ps.crosses(fl.new_edge, h))
                .count() as i64;
            let t0_push = (ps.crossing_count(fl.new_edge, &t0) as i64
                - ps.crossing_count(fl.old_edge, &t0) as i64)
                * 18;
            let undo_t0 = if t0.has_edge(fl.new_edge) { -90 } else { 0 };
            let undo_pen = if prev_removed.contains(&fl.new_edge) { -120 } else { 0 };
            let sc = crosses_other * 120 + t0_push + undo_t0 + undo_pen + rng.gen_range(-4..=16);
            if sc > 0 {
                extra1.push((sc, fl_idx));
            }
        }
        extra1.sort_by(|a, b| b.0.cmp(&a.0));
        for &(_, fl_idx) in extra1.iter().take(max_par) {
            if r1_chosen.len() >= max_par {
                break;
            }
            let fl = ps.flips[fl_idx];
            if !used1.contains(&fl.triangles[0]) && !used1.contains(&fl.triangles[1]) {
                used1.insert(fl.triangles[0]);
                used1.insert(fl.triangles[1]);
                r1_chosen.push(fl_idx);
            }
        }
        if r1_chosen.is_empty() {
            return None;
        }
        let next = apply_parallel_flip(ps, cur, &r1_chosen).ok()?;
        prev_removed = r1_chosen.iter().map(|&idx| ps.flips[idx].old_edge).collect();
        chi_max = chi_max.max(ps.crossing_count(h1, &next));
        states.push(next);
        step_flips.push(r1_chosen);
    }

    // ---------------- Round 2 (step = 2): Zig-Zag Swap ab->xy + Boundary Entries -> chi_3 >= 4 ----------------
    {
        let cur = states.last().unwrap();
        let cands2 = valid_unit_flips_in(ps, cur, None);
        if cands2.is_empty() {
            return None;
        }
        let rem_after = target_ell.saturating_sub(3);
        let max_next_chi: usize = if rem_after >= 5 {
            15
        } else {
            (1usize << rem_after).saturating_sub(1).max(1)
        };
        let mut cur_chis: Vec<usize> = broken_h
            .iter()
            .map(|&(h, _, _)| ps.crossing_count(h, cur))
            .collect();

        let mut scored2: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands2 {
            let fl = ps.flips[fl_idx];
            if broken_h.iter().any(|&(h, _, _)| fl.new_edge == h) {
                continue;
            }
            let c_old_h1 = ps.crosses(fl.old_edge, h1);
            let c_new_h1 = ps.crosses(fl.new_edge, h1);
            let mut sc: i64 = rng.gen_range(-6..=12);

            if fl.old_edge == ab_edge && c_new_h1 {
                // Exact DPD middle zig-zag swap ab -> xy!
                sc += 440;
            } else if c_old_h1 && c_new_h1 {
                // General crossing zig-zag swap (extra bonus if it detaches {a, b}!)
                sc += 310;
                if touches_pivots(fl.old_edge, orig_pivots)
                    && !touches_pivots(fl.new_edge, orig_pivots)
                {
                    sc += 90;
                }
            } else if !c_old_h1 && c_new_h1 {
                // Simultaneous boundary entry driving chi_3 >= 4 (extra bonus if new edge avoids {a, b}!)
                sc += if !touches_pivots(fl.new_edge, orig_pivots) {
                    410
                } else {
                    330
                };
            } else if c_old_h1 && !c_new_h1 {
                // Avoid dropping crossings during Round 2 expansion
                sc -= 260;
            } else {
                // Outer wing flip: monotonically push crossing distance from T0 to keep ell* >= 6!
                let t0_push = (ps.crossing_count(fl.new_edge, &t0) as i64
                    - ps.crossing_count(fl.old_edge, &t0) as i64)
                    * 16;
                sc += t0_push + if t0.has_edge(fl.new_edge) { -70 } else { 10 };
            }

            // Secondary broken_h sleeve expansion (especially staggered h2!)
            for &(h, _, _) in broken_h.iter().skip(1) {
                let co = ps.crosses(fl.old_edge, h);
                let cn = ps.crosses(fl.new_edge, h);
                if !co && cn {
                    sc += 210;
                } else if co && cn {
                    sc += 160;
                } else if co && !cn {
                    sc -= 140;
                }
            }
            if prev_removed.contains(&fl.new_edge) {
                sc -= 180;
            }
            scored2.push((sc, fl_idx));
        }
        scored2.sort_by(|a, b| b.0.cmp(&a.0));

        // Greedily pick disjoint flips respecting Theorem 1's crossing cap `max_next_chi`!
        let mut r2_chosen = Vec::new();
        let mut used2: HashSet<[usize; 3]> = HashSet::new();
        for &(sc, fl_idx) in &scored2 {
            if r2_chosen.len() >= max_par {
                break;
            }
            if sc < -50 && !r2_chosen.is_empty() {
                break;
            }
            let fl = ps.flips[fl_idx];
            if used2.contains(&fl.triangles[0]) || used2.contains(&fl.triangles[1]) {
                continue;
            }
            let mut exceeds = false;
            for (bi, &(h, _, _)) in broken_h.iter().enumerate() {
                let d_plus = usize::from(!ps.crosses(fl.old_edge, h) && ps.crosses(fl.new_edge, h));
                if cur_chis[bi] + d_plus > max_next_chi {
                    exceeds = true;
                    break;
                }
            }
            if exceeds {
                continue;
            }
            for (bi, &(h, _, _)) in broken_h.iter().enumerate() {
                let co = ps.crosses(fl.old_edge, h);
                let cn = ps.crosses(fl.new_edge, h);
                if !co && cn {
                    cur_chis[bi] += 1;
                } else if co && !cn {
                    cur_chis[bi] = cur_chis[bi].saturating_sub(1);
                }
            }
            used2.insert(fl.triangles[0]);
            used2.insert(fl.triangles[1]);
            r2_chosen.push(fl_idx);
        }
        if r2_chosen.is_empty() {
            return None;
        }
        let next = apply_parallel_flip(ps, cur, &r2_chosen).ok()?;
        prev_removed = r2_chosen.iter().map(|&idx| ps.flips[idx].old_edge).collect();
        chi_max = chi_max.max(ps.crossing_count(h1, &next));
        states.push(next);
        step_flips.push(r2_chosen);
    }

    // ---------------- Rounds 3 .. expand_until: Detach {a, b} & keep chi in [2, max_next_chi] ----------------
    let expand_until = target_ell.saturating_sub(2).max(4);
    for step in 3..expand_until {
        let cur = states.last().unwrap();
        let cands = valid_unit_flips_in(ps, cur, None);
        if cands.is_empty() {
            break;
        }
        let rem_after = target_ell.saturating_sub(step + 1);
        let max_next_chi: usize = if rem_after >= 5 {
            15
        } else if rem_after == 0 {
            0
        } else {
            (1usize << rem_after) - 1
        };
        let mut proj_chis: Vec<usize> = broken_h
            .iter()
            .map(|&(h, _, _)| ps.crossing_count(h, cur))
            .collect();
        let need_drop_h1 = proj_chis[0] > max_next_chi;

        let mut scored: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            // Never restore any h in broken_h before >= 5 absent states (and not during expansion)!
            if broken_h.iter().any(|&(h, _, _)| fl.new_edge == h) {
                continue;
            }
            let mut sc: i64 = rng.gen_range(-6..=10);
            for (bi, &(h, _, piv)) in broken_h.iter().enumerate() {
                let co = ps.crosses(fl.old_edge, h);
                let cn = ps.crosses(fl.new_edge, h);
                let old_ab = touches_pivots(fl.old_edge, piv);
                let new_ab = touches_pivots(fl.new_edge, piv);
                let must_drop = proj_chis[bi] > max_next_chi;
                if must_drop {
                    if co && !cn {
                        // Drop crossing edge! Prefer dropping edges touching {a, b} to detach pivots!
                        sc += if old_ab { 380 } else { 220 };
                    } else if co && cn && old_ab && !new_ab {
                        sc += 180;
                    } else if !co && cn {
                        sc -= 350;
                    }
                } else {
                    // Detach {a, b} while keeping chi_t >= 2 (avoid premature collapse to 1!)
                    if co && cn && old_ab && !new_ab {
                        sc += 380; // Detachment zig-zag swap!
                    } else if !co && cn && !new_ab {
                        sc += 300; // Disjoint outer boundary entry!
                    } else if co && !cn && old_ab && proj_chis[bi] >= 2 {
                        sc += 280; // Detachment drop of {a, b}-incident crossing edge!
                    } else if co && cn {
                        sc += 160;
                    } else if !co && cn {
                        sc += 95;
                    } else if co && !cn && proj_chis[bi] <= 2 {
                        sc -= 220; // Don't collapse chi down to 1 prematurely!
                    } else if !co && !cn {
                        // Outer wing flip: keep pushing away from T0 so ell* stays >= 6!
                        let t0_push = (ps.crossing_count(fl.new_edge, &t0) as i64
                            - ps.crossing_count(fl.old_edge, &t0) as i64)
                            * 14;
                        sc += t0_push + if t0.has_edge(fl.new_edge) { -60 } else { 8 };
                    }
                }
            }
            if prev_removed.contains(&fl.new_edge) {
                sc -= 140;
            }
            scored.push((sc, fl_idx));
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0));

        let mut chosen = Vec::new();
        let mut used: HashSet<[usize; 3]> = HashSet::new();
        for &(sc, fl_idx) in &scored {
            if chosen.len() >= max_par {
                break;
            }
            if !need_drop_h1 && sc < -40 && !chosen.is_empty() {
                break;
            }
            let fl = ps.flips[fl_idx];
            if used.contains(&fl.triangles[0]) || used.contains(&fl.triangles[1]) {
                continue;
            }
            // Enforce upper bound max_next_chi AND avoid dropping below 2 while rem_after >= 2 (unless detaching {a,b})
            let mut bad = false;
            for (bi, &(h, _, piv)) in broken_h.iter().enumerate() {
                let co = ps.crosses(fl.old_edge, h);
                let cn = ps.crosses(fl.new_edge, h);
                if !co && cn && proj_chis[bi] + 1 > max_next_chi {
                    bad = true;
                    break;
                }
                if co && !cn && rem_after >= 2 && proj_chis[bi] <= 2 {
                    let is_detach_drop = touches_pivots(fl.old_edge, piv) && proj_chis[bi] == 2;
                    if !is_detach_drop {
                        bad = true;
                        break;
                    }
                }
            }
            if bad {
                continue;
            }
            for (bi, &(h, _, _)) in broken_h.iter().enumerate() {
                let co = ps.crosses(fl.old_edge, h);
                let cn = ps.crosses(fl.new_edge, h);
                if !co && cn {
                    proj_chis[bi] += 1;
                } else if co && !cn {
                    proj_chis[bi] = proj_chis[bi].saturating_sub(1);
                }
            }
            used.insert(fl.triangles[0]);
            used.insert(fl.triangles[1]);
            chosen.push(fl_idx);
        }
        if chosen.is_empty() {
            break;
        }
        let next = apply_parallel_flip(ps, cur, &chosen).ok()?;
        prev_removed = chosen.iter().map(|&idx| ps.flips[idx].old_edge).collect();
        chi_max = chi_max.max(ps.crossing_count(h1, &next));
        states.push(next);
        step_flips.push(chosen);
    }

    // ---------------- Restoration Tail (up to 5 rounds): Enforce consec >= 5 & Detached {c,d} ∩ {a,b} == ∅ ----------------
    for tail_round in 0..5 {
        let cur = states.last().unwrap();
        if broken_h.iter().all(|&(h, _, _)| cur.has_edge(h)) {
            break;
        }
        let cur_step = step_flips.len();
        let h1_chi_cur = ps.crossing_count(h1, cur);
        let cands = valid_unit_flips_in(ps, cur, None);
        let mut scored: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            // Never re-break an already-restored h in broken_h!
            if broken_h.iter().any(|&(h, _, _)| fl.old_edge == h) {
                continue;
            }
            // Check if this flip restores some h ∈ broken_h
            let mut restores_allowed = false;
            let mut restores_detached = false;
            let mut restores_too_early = false;
            for &(h, b_round, piv) in &broken_h {
                if fl.new_edge == h {
                    if cur_step.saturating_sub(b_round) < 5 {
                        restores_too_early = true;
                    } else {
                        restores_allowed = true;
                        if !touches_pivots(fl.old_edge, piv) {
                            restores_detached = true;
                        }
                    }
                }
            }
            if restores_too_early {
                continue;
            }

            let mut delta: i64 = 0;
            let mut detach_drop_bonus: i64 = 0;
            let mut detach_swap_bonus: i64 = 0;
            let mut detach_entry_bonus: i64 = 0;
            for &(h, b_round, piv) in &broken_h {
                if cur.has_edge(h) {
                    continue;
                }
                let co = ps.crosses(fl.old_edge, h);
                let cn = ps.crosses(fl.new_edge, h);
                if co && !cn {
                    delta += 1;
                    // Drop {a, b}-incident crossing edges FIRST so final crossing edge (c, d) is detached!
                    if touches_pivots(fl.old_edge, piv) {
                        detach_drop_bonus += 110;
                    }
                } else if !co && cn {
                    delta -= 1;
                    // If we cannot restore yet (or h1 has chi==1 still attached on early tail), allow a non-{a,b} entry!
                    if !touches_pivots(fl.new_edge, piv)
                        && (cur_step.saturating_sub(b_round) < 5 || (tail_round == 0 && h1_chi_cur == 1 && cur_step < 8))
                    {
                        detach_entry_bonus += 160;
                    }
                } else if co && cn
                    && touches_pivots(fl.old_edge, piv)
                    && !touches_pivots(fl.new_edge, piv)
                {
                    detach_swap_bonus += 240;
                }
            }

            let outer_push = if delta == 0 && detach_swap_bonus == 0 {
                let d_t0 = ps.crossing_count(fl.new_edge, &t0) as i64
                    - ps.crossing_count(fl.old_edge, &t0) as i64;
                d_t0 * 8 + if t0.has_edge(fl.new_edge) { -35 } else { 4 }
            } else {
                0
            };

            let sc = if restores_detached {
                1800
            } else if detach_swap_bonus > 0 && tail_round < 2 && cur_step < 9 {
                950 + detach_swap_bonus
            } else if restores_allowed {
                720
            } else if delta > 0 {
                150 * delta + detach_drop_bonus + rng.gen_range(0..=8)
            } else if detach_entry_bonus > 0 {
                detach_entry_bonus + rng.gen_range(0..=8)
            } else if delta == 0 {
                detach_drop_bonus + outer_push + rng.gen_range(-2..=12)
            } else {
                -60
            };
            if sc > 0 {
                scored.push((sc, fl_idx));
            }
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0));
        let fls = select_disjoint_parallel_flips(ps, &scored, max_par);
        if fls.is_empty() {
            return None;
        }
        let next = apply_parallel_flip(ps, cur, &fls).ok()?;
        chi_max = chi_max.max(ps.crossing_count(h1, &next));
        states.push(next);
        step_flips.push(fls);
    }

    let t_target = states.last().unwrap().clone();
    let actual_ell = step_flips.len();
    if actual_ell < 6 || t_target == t0 {
        return None;
    }
    if !broken_h.iter().all(|&(h, _, _)| t_target.has_edge(h)) {
        return None;
    }

    // Theorem C (#41): require max consecutive absent states >= 5!
    let max_consec = broken_h
        .iter()
        .map(|&(h, _, _)| {
            let mut best = 0usize;
            let mut run = 0usize;
            for st in &states {
                if !st.has_edge(h) {
                    run += 1;
                    best = best.max(run);
                } else {
                    run = 0;
                }
            }
            best
        })
        .max()
        .unwrap_or(0);
    if max_consec < 5 {
        return None;
    }

    // Check full detachment `{c, d} ∩ {a, b} == ∅` on primary broken happy edge h1!
    let mut fully_detached = false;
    for s in (0..actual_ell).rev() {
        if !states[s].has_edge(h1) && states[s + 1].has_edge(h1) {
            if let Some(&fl_idx) = step_flips[s]
                .iter()
                .find(|&&idx| ps.flips[idx].new_edge == h1)
            {
                let fl = ps.flips[fl_idx];
                fully_detached = fl.old_u != orig_pivots[0]
                    && fl.old_u != orig_pivots[1]
                    && fl.old_v != orig_pivots[0]
                    && fl.old_v != orig_pivots[1];
            }
            break;
        }
    }

    verify_parallel_path(ps, &states, &step_flips, &t0, &t_target, false).ok()?;
    Some(DpdPath {
        t0,
        t_target,
        states,
        step_flips,
        chi_max,
        has_reflex_unlock,
        fully_detached,
        is_staggered: actual_staggered,
        max_consec,
    })
}

#[derive(Debug, Clone)]
pub struct DpdConfig {
    pub n_min: usize,
    pub n_max: usize,
    pub ell_min: usize,
    pub ell_max: usize,
    pub trials: usize,
    pub max_secs: Option<u64>,
    pub seed: u64,
    pub artifacts_dir: PathBuf,
    pub near_miss_out: Option<PathBuf>,
    pub top_k: usize,
    pub stop_on_first: bool,
    pub budget: SolveBudget,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DpdSummary {
    pub valid_paths: usize,
    pub low_hull_count: usize,
    pub reflex_unlock_count: usize,
    pub chi_ge4_count: usize,
    pub fully_detached_count: usize,
    pub dpd_full_count: usize,
    pub staggered_count: usize,
    pub core_hits: usize,
    pub crit_nontriv_hits: usize,
    pub crit_unentailed_hits: usize,
    pub budget_exceeded: usize,
    pub counterexamples_found: usize,
    pub witness_paths: Vec<String>,
    pub ell_hist: Vec<usize>,
    pub top_fitness: f64,
    pub elapsed_secs: f64,
}

/// Campaign 3/4 **`construct-dpd`** runner (`L = 6..14`, `n = 8..32`, Theorem C `consec >= 5`):
/// Heavily weights Deep Nested Triangular/Quad Reflex Shells (`h = 3..4`, 5–9 layers), Folded
/// Hairpin Wormhole Corridors (`h = 3..5`), and Reflex-Sleeve DPD cores; synthesizes Double-Pivot
/// Detachment & Staggered Multi-Happy paths, checks `SAT_happy(L)` in ONE call (freezing any UNSAT
/// counterexample immediately to `artifacts/witness_raw_<ts>_c4.json`), tracks `h <= 5`, `chi_max >= 4`,
/// full detachment `{c, d} ∩ {a, b} == ∅`, and `crit_unentailed`, and saves top `ell* >= 6` elites!
pub fn run_construct_dpd(cfg: &DpdConfig) -> Result<DpdSummary, String> {
    let start = Instant::now();
    let found_flag = AtomicBool::new(false);
    let valid_paths = AtomicUsize::new(0);
    let low_hull_count = AtomicUsize::new(0);
    let reflex_unlock_count = AtomicUsize::new(0);
    let chi_ge4_count = AtomicUsize::new(0);
    let fully_detached_count = AtomicUsize::new(0);
    let dpd_full_count = AtomicUsize::new(0);
    let staggered_count = AtomicUsize::new(0);
    let core_hits = AtomicUsize::new(0);
    let crit_hits = AtomicUsize::new(0);
    let unent_hits = AtomicUsize::new(0);
    let budget_hits = AtomicUsize::new(0);
    let cex_count = AtomicUsize::new(0);
    let ell_hist_atomic: Vec<AtomicUsize> = (0..21).map(|_| AtomicUsize::new(0)).collect();
    let witnesses: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let seen_fps: Mutex<HashSet<u64>> = Mutex::new(HashSet::new());
    let top_archive: Mutex<Vec<ScoredCandidate>> = Mutex::new(Vec::new());

    let time_expired = || -> bool {
        cfg.max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    let chunk_size = 128usize;
    let mut offset = 0usize;
    while offset < cfg.trials {
        if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
            break;
        }
        let end = (offset + chunk_size).min(cfg.trials);
        (offset..end).into_par_iter().for_each(|trial_idx| {
            if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
                return;
            }
            let mut rng = StdRng::seed_from_u64(
                cfg.seed
                    .wrapping_add((trial_idx as u64).wrapping_mul(0x9E3779B97F4A7C15)),
            );
            let n = if cfg.n_min == cfg.n_max {
                cfg.n_min
            } else {
                rng.gen_range(cfg.n_min..=cfg.n_max)
            };
            let target_ell = if cfg.ell_min == cfg.ell_max {
                cfg.ell_min
            } else {
                rng.gen_range(cfg.ell_min..=cfg.ell_max)
            };

            // Campaign 4 family mix: heavily weight Deep Nested Shells (h=3..4) & Folded Hairpins (h=3..5) at n>=14!
            let fam_roll = rng.gen_range(0..100);
            let (fam_tag, ps, anchors_opt) = if n >= 14 && fam_roll < 35 {
                if let Some((ns_ps, anchors)) = sample_deep_nested_shell(n, &mut rng) {
                    let use_anc = if !anchors.is_empty() && rng.gen_bool(0.80) {
                        Some(anchors)
                    } else {
                        None
                    };
                    ("nest", ns_ps, use_anc)
                } else {
                    ("str", sample_structured_point_set(n, &mut rng), None)
                }
            } else if n >= 14 && fam_roll < 65 {
                if let Some((hp_ps, anchors)) = sample_folded_hairpin(n, &mut rng) {
                    let use_anc = if !anchors.is_empty() && rng.gen_bool(0.85) {
                        Some(anchors)
                    } else {
                        None
                    };
                    ("hpin", hp_ps, use_anc)
                } else {
                    ("str", sample_structured_point_set(n, &mut rng), None)
                }
            } else if n >= 8 && fam_roll < 85 {
                if let Some((rs_ps, anchors)) = sample_reflex_sleeve_point_set(n, &mut rng) {
                    let use_anc = if rng.gen_bool(0.80) {
                        Some(anchors)
                    } else {
                        None
                    };
                    ("rs", rs_ps, use_anc)
                } else {
                    ("str", sample_structured_point_set(n, &mut rng), None)
                }
            } else {
                ("str", sample_structured_point_set(n, &mut rng), None)
            };

            let Some(dpd) = sample_dpd_path(&ps, anchors_opt.as_deref(), target_ell, &mut rng)
            else {
                return;
            };
            let t0 = dpd.t0;
            let t1 = dpd.t_target;
            let free_flips = dpd.step_flips;
            let actual_ell = free_flips.len();

            valid_paths.fetch_add(1, Ordering::Relaxed);
            ell_hist_atomic[actual_ell.min(20)].fetch_add(1, Ordering::Relaxed);
            if ps.hull.len() <= 5 {
                low_hull_count.fetch_add(1, Ordering::Relaxed);
            }
            if dpd.has_reflex_unlock {
                reflex_unlock_count.fetch_add(1, Ordering::Relaxed);
            }
            if dpd.chi_max >= 4 {
                chi_ge4_count.fetch_add(1, Ordering::Relaxed);
            }
            if dpd.fully_detached {
                fully_detached_count.fetch_add(1, Ordering::Relaxed);
            }
            if dpd.has_reflex_unlock && dpd.chi_max >= 4 && dpd.fully_detached {
                dpd_full_count.fetch_add(1, Ordering::Relaxed);
            }
            if dpd.is_staggered {
                staggered_count.fetch_add(1, Ordering::Relaxed);
            }

            // Fast 1-SAT-call test: SAT_happy(actual_ell)!
            let cnf_h = build_search_cnf(&ps, &t0, &t1, actual_ell, true);
            match solve_cnf(&ps, &t0, &t1, &cnf_h, &[], cfg.budget) {
                Ok(SatOutcome::Unsat { .. }) => {
                    // POTENTIAL COUNTEREXAMPLE! Run unlimited exact evaluation & Cert CNF verification!
                    let exact_opts = EvalOptions {
                        max_ell: actual_ell.max(18),
                        min_ell_for_happy_check: 6,
                        probe_happy_affinity: true,
                        probe_core_and_crit: true,
                        include_witness: true,
                        budget: SolveBudget::UNLIMITED,
                    };
                    if let Ok(rep) = evaluate_instance(&ps, &t0, &t1, exact_opts) {
                        if rep.is_counterexample {
                            cex_count.fetch_add(1, Ordering::Relaxed);
                            if let Ok(p) = freeze_witness(
                                &cfg.artifacts_dir,
                                "c4",
                                &ps,
                                &t0,
                                &t1,
                                &rep,
                            ) {
                                witnesses.lock().unwrap().push(p.display().to_string());
                            }
                            if cfg.stop_on_first {
                                found_flag.store(true, Ordering::Relaxed);
                            }
                        }
                    }
                }
                Ok(SatOutcome::Sat {
                    step_flips: happy_flips,
                    ..
                }) => {
                    // Compute exact UNSAT-core hitlist relative to our constructed DPD path P_free
                    let core_res = compute_unsat_core_hitlist(
                        &ps,
                        &t0,
                        &t1,
                        actual_ell,
                        &free_flips,
                        cfg.budget,
                    );
                    let has_core = matches!(core_res, CoreHitlist::Core { .. });
                    let cg = if has_core {
                        Some(compute_critical_gap_quads(
                            &ps,
                            &t0,
                            &t1,
                            actual_ell,
                            &happy_flips,
                            cfg.budget,
                        ))
                    } else {
                        None
                    };
                    if has_core {
                        core_hits.fetch_add(1, Ordering::Relaxed);
                        let has_crit_nt = cg
                            .as_ref()
                            .map_or(false, |c| !c.crit_nontriv_flips.is_empty());
                        let has_unent = cg
                            .as_ref()
                            .map_or(false, |c| !c.crit_unentailed_flips.is_empty());
                        if has_crit_nt {
                            crit_hits.fetch_add(1, Ordering::Relaxed);
                        }
                        if has_unent {
                            unent_hits.fetch_add(1, Ordering::Relaxed);
                        }
                        let small_core = matches!(core_res, CoreHitlist::Core { ref core_flips, .. } if core_flips.len() <= 4);
                        let is_dpd_star = dpd.chi_max >= 4 && dpd.fully_detached;
                        if has_unent || has_crit_nt || small_core || is_dpd_star {
                            let fp = instance_fingerprint(&ps, &t0, &t1);
                            let is_new = seen_fps.lock().unwrap().insert(fp);
                            if is_new {
                                let opts = EvalOptions {
                                    max_ell: actual_ell.max(18),
                                    min_ell_for_happy_check: 6,
                                    probe_happy_affinity: true,
                                    probe_core_and_crit: true,
                                    include_witness: false,
                                    budget: cfg.budget,
                                };
                                if let Ok(rep) = evaluate_instance(&ps, &t0, &t1, opts) {
                                    if rep.is_counterexample {
                                        cex_count.fetch_add(1, Ordering::Relaxed);
                                        if let Ok(p) = freeze_witness(
                                            &cfg.artifacts_dir,
                                            "c4",
                                            &ps,
                                            &t0,
                                            &t1,
                                            &rep,
                                        ) {
                                            witnesses.lock().unwrap().push(p.display().to_string());
                                        }
                                        if cfg.stop_on_first {
                                            found_flag.store(true, Ordering::Relaxed);
                                        }
                                    }
                                    // Keep true ell* >= 6 elites in Campaign 4A archive!
                                    if rep.ell_free.unwrap_or(0) >= 6 {
                                        let fit = compute_fitness(&rep);
                                        let mut arch = top_archive.lock().unwrap();
                                        if arch.len() < cfg.top_k * 2
                                            || fit > arch.last().map(|x| x.fitness).unwrap_or(-1e9)
                                        {
                                            let mode_tag = if dpd.is_staggered { "stag" } else { "dpd" };
                                            let det_tag = if dpd.fully_detached { "_det" } else { "" };
                                            let ru_tag = if dpd.has_reflex_unlock { "_ru" } else { "" };
                                            let name = format!(
                                                "{}_{}_n{}_h{}_L{}_chi{}{}{}_{}",
                                                fam_tag,
                                                mode_tag,
                                                n,
                                                ps.hull.len(),
                                                actual_ell,
                                                dpd.chi_max,
                                                det_tag,
                                                ru_tag,
                                                trial_idx
                                            );
                                            arch.push(ScoredCandidate {
                                                fitness: fit,
                                                instance: InstanceJson::from_parts(name, &ps, &t0, &t1),
                                                report: rep,
                                            });
                                            arch.sort_by(|a, b| b.fitness.total_cmp(&a.fitness));
                                            arch.truncate(cfg.top_k);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Ok(SatOutcome::BudgetExceeded { .. }) | Err(_) => {
                    budget_hits.fetch_add(1, Ordering::Relaxed);
                }
            }
        });
        offset = end;
        if offset % 2048 == 0 {
            let vp = valid_paths.load(Ordering::Relaxed);
            let dt = start.elapsed().as_secs_f64();
            let lh = low_hull_count.load(Ordering::Relaxed);
            let c4 = chi_ge4_count.load(Ordering::Relaxed);
            let det = fully_detached_count.load(Ordering::Relaxed);
            let full = dpd_full_count.load(Ordering::Relaxed);
            println!(
                "[construct-dpd {:>5.1}s] valid={} ({:.0}/s) h<=5={} ({:.0}%) chi>=4={} ({:.1}%) det={} full={} stag={} core={} c_nt={} unent={} bdg={} cex={}",
                dt,
                vp,
                (vp as f64) / dt.max(0.001),
                lh,
                100.0 * (lh as f64) / (vp.max(1) as f64),
                c4,
                100.0 * (c4 as f64) / (vp.max(1) as f64),
                det,
                full,
                staggered_count.load(Ordering::Relaxed),
                core_hits.load(Ordering::Relaxed),
                crit_hits.load(Ordering::Relaxed),
                unent_hits.load(Ordering::Relaxed),
                budget_hits.load(Ordering::Relaxed),
                cex_count.load(Ordering::Relaxed)
            );
        }
    }

    let arch = top_archive.into_inner().unwrap();
    let top_fitness = arch.first().map(|x| x.fitness).unwrap_or(0.0);
    if let Some(ref out_path) = cfg.near_miss_out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let json = serde_json::to_string_pretty(&arch).map_err(|e| e.to_string())?;
        fs::write(out_path, json).map_err(|e| e.to_string())?;
    }

    let ell_hist: Vec<usize> = ell_hist_atomic.into_iter().map(|a| a.into_inner()).collect();
    Ok(DpdSummary {
        valid_paths: valid_paths.load(Ordering::Relaxed),
        low_hull_count: low_hull_count.load(Ordering::Relaxed),
        reflex_unlock_count: reflex_unlock_count.load(Ordering::Relaxed),
        chi_ge4_count: chi_ge4_count.load(Ordering::Relaxed),
        fully_detached_count: fully_detached_count.load(Ordering::Relaxed),
        dpd_full_count: dpd_full_count.load(Ordering::Relaxed),
        staggered_count: staggered_count.load(Ordering::Relaxed),
        core_hits: core_hits.load(Ordering::Relaxed),
        crit_nontriv_hits: crit_hits.load(Ordering::Relaxed),
        crit_unentailed_hits: unent_hits.load(Ordering::Relaxed),
        budget_exceeded: budget_hits.load(Ordering::Relaxed),
        counterexamples_found: cex_count.load(Ordering::Relaxed),
        witness_paths: witnesses.into_inner().unwrap(),
        ell_hist,
        top_fitness,
        elapsed_secs: start.elapsed().as_secs_f64(),
    })
}

/// Perturb an existing instance `(ps, t0, t_target)` via one of 5 targeted evolutionary mutations.
pub fn mutate_instance(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    n_min: usize,
    n_max: usize,
    rng: &mut impl Rng,
) -> Option<(PointSet, Triangulation, Triangulation)> {
    let op = rng.gen_range(0..100);
    let int_happy = t0.interior_happy_edges(t_target, ps);

    if op < 35 {
        // Op 1: Perturb 1-2 vertex coordinates (can cross collinearity boundaries to block happy-preserving quads!)
        let mut pts = ps.points.clone();
        let num_moves = rng.gen_range(1..=2);
        let step = if rng.gen_bool(0.5) { 25 } else { 90 };
        for _ in 0..num_moves {
            let v = rng.gen_range(0..pts.len());
            pts[v].x += rng.gen_range(-step..=step);
            pts[v].y += rng.gen_range(-step..=step);
        }
        let new_ps = PointSet::new(pts).ok()?;
        if !new_ps.is_non_convex() {
            return None;
        }
        let raw_h: Vec<[usize; 2]> = int_happy
            .iter()
            .map(|&e| {
                let (u, v) = ps.edges[e];
                [u, v]
            })
            .collect();
        let raw0 = t0.to_raw_edges(ps);
        let raw1 = t_target.to_raw_edges(ps);
        // Fast path if exact triangulations remain valid after coordinate move
        let new_t0 = Triangulation::from_raw_edges(&new_ps, &raw0)
            .ok()
            .or_else(|| repair_triangulation(&new_ps, &raw_h, &raw0, rng))?;
        let new_t1 = Triangulation::from_raw_edges(&new_ps, &raw1)
            .ok()
            .or_else(|| repair_triangulation(&new_ps, &raw_h, &raw1, rng))?;
        Some((new_ps, new_t0, new_t1))
    } else if op < 65 {
        // Op 2: Flip walk on T0 and/or T_target preserving 1..=3 interior happy edges
        let protect = if int_happy.len() > 3 {
            let mut sub = int_happy.clone();
            sub.shuffle(rng);
            sub.truncate(rng.gen_range(1..=3));
            sub
        } else {
            int_happy.clone()
        };
        let steps0 = rng.gen_range(0..=2);
        let steps1 = rng.gen_range(1..=3);
        let new_t0 = random_flip_walk(ps, t0, steps0, &protect, rng);
        let new_t1 = random_flip_walk(ps, t_target, steps1, &protect, rng);
        if new_t0 == new_t1 {
            return None;
        }
        Some((ps.clone(), new_t0, new_t1))
    } else if op < 80 {
        // Op 3: Re-triangulate T_target (or T_0) anti-correlated around kept happy edges
        let mut forced: Vec<usize> = int_happy
            .into_iter()
            .filter(|&e| !ps.flips_removing[e].is_empty())
            .collect();
        if forced.is_empty() {
            let (new_t0, new_t1) = sample_high_distance_pair(ps, 1, 3, rng)?;
            return Some((ps.clone(), new_t0, new_t1));
        }
        if forced.len() > 3 {
            forced.shuffle(rng);
            forced.truncate(rng.gen_range(1..=3));
        }
        if rng.gen_bool(0.5) {
            let new_t1 = anti_correlated_triangulation(ps, &forced, t0, rng).ok()?;
            Some((ps.clone(), t0.clone(), new_t1))
        } else {
            let new_t0 = anti_correlated_triangulation(ps, &forced, t_target, rng).ok()?;
            Some((ps.clone(), new_t0, t_target.clone()))
        }
    } else if op < 92 && ps.n < n_max {
        // Op 4: Insert interior reflex blocker vertex preserving all existing edges
        mutate_insert_interior_point(ps, t0, t_target, rng)
    } else if ps.n > n_min {
        // Op 5: Drop a random vertex and repair
        let drop_v = rng.gen_range(0..ps.n);
        let new_pts: Vec<Point> = ps
            .points
            .iter()
            .enumerate()
            .filter_map(|(i, &p)| if i != drop_v { Some(p) } else { None })
            .collect();
        let new_ps = PointSet::new(new_pts).ok()?;
        if !new_ps.is_non_convex() {
            return None;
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
        let remap_edges = |edges: &[usize]| -> Vec<[usize; 2]> {
            edges
                .iter()
                .filter_map(|&e| {
                    let (u, v) = ps.edges[e];
                    Some([remap(u)?, remap(v)?])
                })
                .collect()
        };
        let rem_h = remap_edges(&int_happy);
        let rem0 = remap_edges(&t0.edges);
        let rem1 = remap_edges(&t_target.edges);
        let new_t0 = repair_triangulation(&new_ps, &rem_h, &rem0, rng)?;
        let new_t1 = repair_triangulation(&new_ps, &rem_h, &rem1, rng)?;
        Some((new_ps, new_t0, new_t1))
    } else {
        // Fallback: new pair on same point set
        let (new_t0, new_t1) = sample_high_distance_pair(ps, 1, 3, rng)?;
        Some((ps.clone(), new_t0, new_t1))
    }
}

#[derive(Debug, Clone)]
pub struct SweepConfig {
    pub n_min: usize,
    pub n_max: usize,
    pub trials: usize,
    pub min_ell: usize,
    pub max_secs: Option<u64>,
    pub seed: u64,
    pub seeds_input: Vec<PathBuf>,
    pub perturbations_per_seed: usize,
    pub artifacts_dir: PathBuf,
    pub near_miss_out: Option<PathBuf>,
    pub top_k: usize,
    pub stop_on_first: bool,
    pub budget: SolveBudget,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchSummary {
    pub evaluated: usize,
    pub nontrivial_checked: usize,
    pub natural_breaks_happy: usize,
    pub can_force_happy_break: usize,
    pub can_force_long_happy_break: usize,
    pub budget_exceeded: usize,
    pub counterexamples_found: usize,
    pub witness_paths: Vec<String>,
    /// Histogram of `ell_free` (buckets 0..=15, bucket 16 = >=16).
    pub ell_hist: Vec<usize>,
    pub top_fitness: f64,
    pub elapsed_secs: f64,
}

fn load_seed_instances_multi(paths: &[PathBuf]) -> Result<Vec<InstanceJson>, String> {
    let mut out = Vec::new();
    for sp in paths {
        let raw = fs::read_to_string(sp)
            .map_err(|e| format!("Read seeds {}: {}", sp.display(), e))?;
        let val: serde_json::Value = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
        if let Ok(scored) = serde_json::from_value::<Vec<ScoredCandidate>>(val.clone()) {
            for sc in scored {
                out.push(sc.instance);
            }
        } else if let Ok(insts) = serde_json::from_value::<Vec<InstanceJson>>(val.clone()) {
            out.extend(insts);
        } else if let Ok(single) = serde_json::from_value::<InstanceJson>(val) {
            out.push(single);
        } else {
            return Err(format!("Unrecognized seed JSON format in {}", sp.display()));
        }
    }
    Ok(out)
}

/// Run Tier A (seed evaluation + perturbations) and/or Tier B (multi-threaded non-convex sweep).
pub fn run_sweep(cfg: &SweepConfig) -> Result<SearchSummary, String> {
    let start = Instant::now();
    let opts = EvalOptions {
        max_ell: 14,
        min_ell_for_happy_check: cfg.min_ell,
        probe_happy_affinity: true,
        probe_core_and_crit: false, // keep Tier B sweeps at maximum 20k+/s throughput
        include_witness: false,
        budget: cfg.budget,
    };

    let found_flag = AtomicBool::new(false);
    let evaluated = AtomicUsize::new(0);
    let nontrivial = AtomicUsize::new(0);
    let nat_breaks = AtomicUsize::new(0);
    let force_breaks = AtomicUsize::new(0);
    let long_breaks = AtomicUsize::new(0);
    let budget_hits = AtomicUsize::new(0);
    let cex_count = AtomicUsize::new(0);
    let ell_hist_atomic: Vec<AtomicUsize> = (0..17).map(|_| AtomicUsize::new(0)).collect();
    let witnesses: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let top_archive: Mutex<Vec<ScoredCandidate>> = Mutex::new(Vec::new());

    let time_expired = || -> bool {
        cfg.max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    let record_candidate = |name: String,
                            ps: &PointSet,
                            t0: &Triangulation,
                            t1: &Triangulation,
                            report: EvalReport| {
        evaluated.fetch_add(1, Ordering::Relaxed);
        if let Some(ell) = report.ell_free {
            ell_hist_atomic[ell.min(16)].fetch_add(1, Ordering::Relaxed);
        }
        if report.budget_exceeded {
            budget_hits.fetch_add(1, Ordering::Relaxed);
        }
        if !report.skipped_trivial && report.ell_free.unwrap_or(0) >= cfg.min_ell {
            nontrivial.fetch_add(1, Ordering::Relaxed);
        }
        if report.natural_breaks_happy {
            nat_breaks.fetch_add(1, Ordering::Relaxed);
        }
        if report.can_force_happy_break {
            force_breaks.fetch_add(1, Ordering::Relaxed);
        }
        if report.can_force_long_happy_break {
            long_breaks.fetch_add(1, Ordering::Relaxed);
        }
        if report.is_counterexample {
            cex_count.fetch_add(1, Ordering::Relaxed);
            if let Ok(path) = freeze_witness(&cfg.artifacts_dir, "sweep", ps, t0, t1, &report) {
                witnesses.lock().unwrap().push(path.display().to_string());
            }
            if cfg.stop_on_first {
                found_flag.store(true, Ordering::Relaxed);
            }
        }
        let fit = compute_fitness(&report);
        if fit > 0.0 {
            let mut arch = top_archive.lock().unwrap();
            if arch.len() < cfg.top_k * 2 || fit > arch.last().map(|x| x.fitness).unwrap_or(-1e9) {
                arch.push(ScoredCandidate {
                    fitness: fit,
                    instance: InstanceJson::from_parts(name, ps, t0, t1),
                    report,
                });
                arch.sort_by(|a, b| b.fitness.total_cmp(&a.fitness));
                arch.truncate(cfg.top_k);
            }
        }
    };

    // Tier A: optional seed batches + targeted perturbations
    if !cfg.seeds_input.is_empty() {
        let seeds = load_seed_instances_multi(&cfg.seeds_input)?;
        seeds.into_par_iter().enumerate().for_each(|(si, inst)| {
            if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
                return;
            }
            let Ok((ps, t0, t1)) = inst.parse() else {
                return;
            };
            let mut seed_ell = None;
            if let Ok(rep) = evaluate_instance(&ps, &t0, &t1, opts) {
                seed_ell = rep.ell_free;
                record_candidate(inst.name.clone(), &ps, &t0, &t1, rep);
            }
            let mut rng = StdRng::seed_from_u64(
                cfg.seed ^ ((si as u64).wrapping_mul(0x9E3779B97F4A7C15)),
            );
            for pi in 0..cfg.perturbations_per_seed {
                if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
                    break;
                }
                let mutated = if pi % 3 == 0 && seed_ell.unwrap_or(0) >= 5 {
                    mutate_quad_block(
                        &ps,
                        &t0,
                        &t1,
                        seed_ell.unwrap(),
                        cfg.n_max.max(ps.n + 2),
                        cfg.budget,
                        &mut rng,
                    )
                    .or_else(|| {
                        mutate_instance(&ps, &t0, &t1, cfg.n_min, cfg.n_max.max(ps.n + 2), &mut rng)
                    })
                } else {
                    mutate_instance(&ps, &t0, &t1, cfg.n_min, cfg.n_max.max(ps.n + 2), &mut rng)
                };
                if let Some((mps, mt0, mt1)) = mutated {
                    if let Ok(rep) = evaluate_instance(&mps, &mt0, &mt1, opts) {
                        record_candidate(
                            format!("{}_p{}", inst.name, pi),
                            &mps,
                            &mt0,
                            &mt1,
                            rep,
                        );
                    }
                }
            }
        });
    }

    // Tier B: Multi-threaded structured non-convex sweep across n_min..=n_max in chunks so time-box checks cleanly
    let chunk_size = 512usize;
    let mut offset = 0usize;
    while offset < cfg.trials {
        if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
            break;
        }
        let end = (offset + chunk_size).min(cfg.trials);
        (offset..end).into_par_iter().for_each(|trial_idx| {
            if (cfg.stop_on_first && found_flag.load(Ordering::Relaxed)) || time_expired() {
                return;
            }
            let mut rng = StdRng::seed_from_u64(
                cfg.seed
                    .wrapping_add((trial_idx as u64).wrapping_mul(0xBF58476D1CE4E5B9)),
            );
            let n = if cfg.n_min == cfg.n_max {
                cfg.n_min
            } else {
                rng.gen_range(cfg.n_min..=cfg.n_max)
            };
            let ps = sample_structured_point_set(n, &mut rng);
            if let Some((t0, t1)) = sample_high_distance_pair(&ps, 1, 3, &mut rng) {
                if let Ok(rep) = evaluate_instance(&ps, &t0, &t1, opts) {
                    record_candidate(format!("sweep_n{}_{}", n, trial_idx), &ps, &t0, &t1, rep);
                }
            }
        });
        offset = end;
        if offset % 10_240 == 0 {
            let ev = evaluated.load(Ordering::Relaxed);
            let chk = nontrivial.load(Ordering::Relaxed);
            let l4 = long_breaks.load(Ordering::Relaxed);
            let dt = start.elapsed().as_secs_f64();
            println!(
                "[sweep {:>6.1}s] eval={} ({:.0}/s) checked(ell>={})={} long4={} cex={}",
                dt,
                ev,
                (ev as f64) / dt.max(0.001),
                cfg.min_ell,
                chk,
                l4,
                cex_count.load(Ordering::Relaxed)
            );
        }
    }

    let arch = top_archive.into_inner().unwrap();
    let top_fitness = arch.first().map(|x| x.fitness).unwrap_or(0.0);
    if let Some(ref out_path) = cfg.near_miss_out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let json = serde_json::to_string_pretty(&arch).map_err(|e| e.to_string())?;
        fs::write(out_path, json).map_err(|e| e.to_string())?;
    }

    let ell_hist: Vec<usize> = ell_hist_atomic
        .into_iter()
        .map(|a| a.into_inner())
        .collect();

    Ok(SearchSummary {
        evaluated: evaluated.load(Ordering::Relaxed),
        nontrivial_checked: nontrivial.load(Ordering::Relaxed),
        natural_breaks_happy: nat_breaks.load(Ordering::Relaxed),
        can_force_happy_break: force_breaks.load(Ordering::Relaxed),
        can_force_long_happy_break: long_breaks.load(Ordering::Relaxed),
        budget_exceeded: budget_hits.load(Ordering::Relaxed),
        counterexamples_found: cex_count.load(Ordering::Relaxed),
        witness_paths: witnesses.into_inner().unwrap(),
        ell_hist,
        top_fitness,
        elapsed_secs: start.elapsed().as_secs_f64(),
    })
}

#[derive(Debug, Clone)]
pub struct EvolveConfig {
    pub n_min: usize,
    pub n_max: usize,
    pub min_ell: usize,
    pub max_secs: Option<u64>,
    pub generations: usize,
    pub pop_size: usize,
    pub children_per_gen: usize,
    pub seed: u64,
    pub seeds_input: Vec<PathBuf>,
    pub artifacts_dir: PathBuf,
    pub near_miss_out: Option<PathBuf>,
    pub top_k_save: usize,
    pub stop_on_first: bool,
    pub budget: SolveBudget,
}

#[derive(Clone)]
struct Individual {
    name: String,
    ps: PointSet,
    t0: Triangulation,
    t1: Triangulation,
    report: EvalReport,
    fitness: f64,
}

/// Combinatorial fingerprint (`(n, hull_edges, empty-quad flip set, t0, t_target)`) —
/// strictly invariant under order-type-preserving coordinate jitters (#25/#28 fix!),
/// preventing coordinate clones from crowding out distinct combinatorial niches!
fn instance_fingerprint(ps: &PointSet, t0: &Triangulation, t1: &Triangulation) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    ps.n.hash(&mut h);
    ps.hull_edges.hash(&mut h);
    for fl in &ps.flips {
        (fl.old_edge, fl.new_edge).hash(&mut h);
    }
    t0.edges.hash(&mut h);
    t1.edges.hash(&mut h);
    h.finish()
}

/// Truncate population preserving niche diversity:
/// keeps the top `pop_size / 2` global elites, then fills remaining slots with diverse
/// `(n, ell_free)` niche champions (at most 6 per `(n, ell_free)` niche) so evolution never
/// collapses onto near-clones of a single `n`/`ell`.
fn prune_population_diverse(pop: &mut Vec<Individual>, pop_size: usize) {
    pop.sort_by(|a, b| b.fitness.total_cmp(&a.fitness));
    if pop.len() <= pop_size {
        return;
    }
    let mut kept = Vec::with_capacity(pop_size);
    let mut niche_counts: std::collections::HashMap<(usize, usize), usize> =
        std::collections::HashMap::new();
    let max_per_niche = (pop_size / 6).max(4);
    let mut deferred = Vec::new();

    for ind in pop.drain(..) {
        let niche = (ind.ps.n, ind.report.ell_free.unwrap_or(0));
        let cnt = niche_counts.entry(niche).or_insert(0);
        if kept.len() < pop_size && *cnt < max_per_niche {
            *cnt += 1;
            kept.push(ind);
        } else {
            deferred.push(ind);
        }
    }
    for ind in deferred {
        if kept.len() >= pop_size {
            break;
        }
        kept.push(ind);
    }
    kept.sort_by(|a, b| b.fitness.total_cmp(&a.fitness));
    *pop = kept;
}

/// Tier C evolutionary mutation loop (`n = 12..24` default) maximizing long-duration (>= 4 step)
/// happy-break affinity, surgical quad-blocking, and `SAT_happy`/`SAT_free` conflict ratio,
/// saving top near-misses and immediately freezing any counterexample.
pub fn run_evolve(cfg: &EvolveConfig) -> Result<SearchSummary, String> {
    let start = Instant::now();
    let opts = EvalOptions {
        max_ell: 18,
        min_ell_for_happy_check: cfg.min_ell,
        probe_happy_affinity: true,
        probe_core_and_crit: true, // exact crit_nontriv + |Core| structural fitness!
        include_witness: false,
        budget: cfg.budget,
    };

    struct EvoCounters {
        total_eval: usize,
        total_checked: usize,
        total_nat: usize,
        total_force: usize,
        total_long: usize,
        total_budget: usize,
        total_cex: usize,
        ell_hist: Vec<usize>,
    }

    let mut counters = EvoCounters {
        total_eval: 0,
        total_checked: 0,
        total_nat: 0,
        total_force: 0,
        total_long: 0,
        total_budget: 0,
        total_cex: 0,
        ell_hist: vec![0usize; 21],
    };
    let mut witness_paths = Vec::new();
    let mut seen_fps: HashSet<u64> = HashSet::new();

    let time_expired = || -> bool {
        cfg.max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    // Build initial population from all provided seed files + fresh structured non-convex instances
    let mut initial_raw: Vec<(String, PointSet, Triangulation, Triangulation)> = Vec::new();
    if !cfg.seeds_input.is_empty() {
        let seeds = load_seed_instances_multi(&cfg.seeds_input)?;
        for inst in seeds {
            if let Ok((ps, t0, t1)) = inst.parse() {
                if ps.n >= cfg.n_min.saturating_sub(2) && ps.n <= cfg.n_max {
                    initial_raw.push((inst.name, ps, t0, t1));
                }
            }
        }
    }

    let need_fresh = cfg.pop_size.saturating_mul(2).saturating_sub(initial_raw.len());
    let fresh_items: Vec<_> = (0..need_fresh)
        .into_par_iter()
        .filter_map(|i| {
            let mut rng = StdRng::seed_from_u64(
                cfg.seed
                    .wrapping_add((i as u64).wrapping_mul(0x94D049BB133111EB)),
            );
            let n = if cfg.n_min == cfg.n_max {
                cfg.n_min
            } else {
                rng.gen_range(cfg.n_min..=cfg.n_max)
            };
            let ps = sample_structured_point_set(n, &mut rng);
            let (t0, t1) = sample_high_distance_pair(&ps, 1, 3, &mut rng)?;
            Some((format!("init_n{}_{}", n, i), ps, t0, t1))
        })
        .collect();
    initial_raw.extend(fresh_items);

    let eval_batch =
        |batch: Vec<(String, PointSet, Triangulation, Triangulation)>| -> Vec<Individual> {
            batch
                .into_par_iter()
                .filter_map(|(name, ps, t0, t1)| {
                    if time_expired() {
                        return None;
                    }
                    let rep = evaluate_instance(&ps, &t0, &t1, opts).ok()?;
                    let fit = compute_fitness(&rep);
                    Some(Individual {
                        name,
                        ps,
                        t0,
                        t1,
                        report: rep,
                        fitness: fit,
                    })
                })
                .collect()
        };

    let ingest = |inds: Vec<Individual>,
                  pop: &mut Vec<Individual>,
                  seen: &mut HashSet<u64>,
                  wpaths: &mut Vec<String>,
                  cnt: &mut EvoCounters|
     -> bool {
        let mut hit_cex = false;
        for ind in inds {
            cnt.total_eval += 1;
            if let Some(ell) = ind.report.ell_free {
                cnt.ell_hist[ell.min(20)] += 1;
            }
            if ind.report.budget_exceeded {
                cnt.total_budget += 1;
            }
            if !ind.report.skipped_trivial && ind.report.ell_free.unwrap_or(0) >= cfg.min_ell {
                cnt.total_checked += 1;
            }
            if ind.report.natural_breaks_happy {
                cnt.total_nat += 1;
            }
            if ind.report.can_force_happy_break {
                cnt.total_force += 1;
            }
            if ind.report.can_force_long_happy_break {
                cnt.total_long += 1;
            }
            if ind.report.is_counterexample {
                cnt.total_cex += 1;
                hit_cex = true;
                if let Ok(p) = freeze_witness(
                    &cfg.artifacts_dir,
                    "c4",
                    &ind.ps,
                    &ind.t0,
                    &ind.t1,
                    &ind.report,
                ) {
                    wpaths.push(p.display().to_string());
                }
            }
            let fp = instance_fingerprint(&ind.ps, &ind.t0, &ind.t1);
            if seen.insert(fp) {
                pop.push(ind);
            }
        }
        prune_population_diverse(pop, cfg.pop_size);
        hit_cex
    };

    let mut population: Vec<Individual> = Vec::new();
    let init_eval = eval_batch(initial_raw);
    let found_early = ingest(
        init_eval,
        &mut population,
        &mut seen_fps,
        &mut witness_paths,
        &mut counters,
    );

    if !(cfg.stop_on_first && found_early) {
        for gen in 0..cfg.generations {
            if population.is_empty() || time_expired() {
                break;
            }
            let pop_snapshot = &population;
            let gen_seed = cfg
                .seed
                .wrapping_add(((gen + 1) as u64).wrapping_mul(0xD6E8FEB86659FD93));

            let children_raw: Vec<_> = (0..cfg.children_per_gen)
                .into_par_iter()
                .filter_map(|ci| {
                    if time_expired() {
                        return None;
                    }
                    let mut rng = StdRng::seed_from_u64(
                        gen_seed.wrapping_add((ci as u64).wrapping_mul(0xA0761D6478BD642F)),
                    );
                    let roll = rng.gen_range(0..100);
                    if roll < 14 {
                        // Fresh Campaign 4 Deep-Reflex / Folded-Hairpin / DPD constructive immigrant
                        let n = if cfg.n_min == cfg.n_max {
                            cfg.n_min
                        } else {
                            rng.gen_range(cfg.n_min..=cfg.n_max)
                        };
                        let fam = rng.gen_range(0..100);
                        let (ftag, ps, anchors_opt) = if n >= 14 && fam < 35 {
                            if let Some((ns, a)) = sample_deep_nested_shell(n, &mut rng) {
                                ("nest", ns, if a.is_empty() { None } else { Some(a) })
                            } else {
                                ("str", sample_structured_point_set(n, &mut rng), None)
                            }
                        } else if n >= 14 && fam < 70 {
                            if let Some((hp, a)) = sample_folded_hairpin(n, &mut rng) {
                                ("hpin", hp, if a.is_empty() { None } else { Some(a) })
                            } else {
                                ("str", sample_structured_point_set(n, &mut rng), None)
                            }
                        } else if n >= 8 && fam < 88 {
                            if let Some((rs_ps, a)) = sample_reflex_sleeve_point_set(n, &mut rng) {
                                ("rs", rs_ps, Some(a))
                            } else {
                                ("str", sample_structured_point_set(n, &mut rng), None)
                            }
                        } else {
                            ("str", sample_structured_point_set(n, &mut rng), None)
                        };
                        let target_l = rng.gen_range(6..=13);
                        if let Some(dpd) =
                            sample_dpd_path(&ps, anchors_opt.as_deref(), target_l, &mut rng)
                        {
                            let tag = if dpd.is_staggered { "stag" } else { "dpd" };
                            return Some((
                                format!("{}_{}_g{}_n{}_h{}_chi{}_{}", ftag, tag, gen, n, ps.hull.len(), dpd.chi_max, ci),
                                ps,
                                dpd.t0,
                                dpd.t_target,
                            ));
                        }
                        let (t0, t1) = sample_high_distance_pair(&ps, 1, 3, &mut rng)?;
                        return Some((format!("imm_g{}_n{}_{}", gen, n, ci), ps, t0, t1));
                    } else if roll < 20 {
                        let n = if cfg.n_min == cfg.n_max {
                            cfg.n_min
                        } else {
                            rng.gen_range(cfg.n_min..=cfg.n_max)
                        };
                        let ps = sample_structured_point_set(n, &mut rng);
                        let (t0, t1) = sample_high_distance_pair(&ps, 1, 3, &mut rng)?;
                        return Some((format!("imm_g{}_n{}_{}", gen, n, ci), ps, t0, t1));
                    }
                    // Tournament selection (size 3)
                    let mut best_idx = rng.gen_range(0..pop_snapshot.len());
                    for _ in 0..2 {
                        let cand = rng.gen_range(0..pop_snapshot.len());
                        if pop_snapshot[cand].fitness > pop_snapshot[best_idx].fitness {
                            best_idx = cand;
                        }
                    }
                    let parent = &pop_snapshot[best_idx];

                    // Targeted Core/Critical-Quad Destruction:
                    // - 65% when parent has GP-unentailed critical gap quad (deformable!)
                    // - 50% when parent has Core or crit_nontriv (Strategy D happy-chord blockers + local repair!)
                    if let Some(ell_star) = parent.report.ell_free {
                        let core_prob = if parent.report.crit_unentailed > 0 {
                            65
                        } else if parent.report.crit_nontriv > 0 || parent.report.core_exists {
                            50
                        } else {
                            30
                        };
                        if ell_star >= cfg.min_ell
                            && (parent.report.crit_unentailed > 0
                                || parent.report.crit_nontriv > 0
                                || parent.report.core_exists
                                || parent.report.can_force_long_happy_break
                                || parent.report.can_force_happy_break)
                            && rng.gen_range(0..100) < core_prob
                        {
                            if let Some((mps, mt0, mt1)) = mutate_quad_block(
                                &parent.ps,
                                &parent.t0,
                                &parent.t1,
                                ell_star,
                                cfg.n_max,
                                cfg.budget,
                                &mut rng,
                            ) {
                                return Some((
                                    format!("qblk_g{}_n{}_{}", gen, mps.n, ci),
                                    mps,
                                    mt0,
                                    mt1,
                                ));
                            }
                        }
                    }

                    let (mps, mt0, mt1) = mutate_instance(
                        &parent.ps,
                        &parent.t0,
                        &parent.t1,
                        cfg.n_min,
                        cfg.n_max,
                        &mut rng,
                    )?;
                    Some((format!("evo_g{}_n{}_{}", gen, mps.n, ci), mps, mt0, mt1))
                })
                .collect();

            let evaluated_children = eval_batch(children_raw);
            let hit_cex = ingest(
                evaluated_children,
                &mut population,
                &mut seen_fps,
                &mut witness_paths,
                &mut counters,
            );

            if let Some(best) = population.first() {
                if gen % 3 == 0 || gen + 1 == cfg.generations || hit_cex || time_expired() {
                    let dt = start.elapsed().as_secs_f64();
                    println!(
                        "[evolve gen {:>3}/{} {:>5.1}s] eval={} ({:.0}/s) chk={} long4={} cex={} | best: {} (fit={:.1}, n={}, h={}, ell={:?}, unent={}, c_nt={}, core={:?}, consec={})",
                        gen + 1,
                        cfg.generations,
                        dt,
                        counters.total_eval,
                        (counters.total_eval as f64) / dt.max(0.001),
                        counters.total_checked,
                        counters.total_long,
                        counters.total_cex,
                        best.name,
                        best.fitness,
                        best.ps.n,
                        best.report.hull_size,
                        best.report.ell_free,
                        best.report.crit_unentailed,
                        best.report.crit_nontriv,
                        best.report.core_size,
                        best.report.natural_max_consec_broken,
                    );
                }
            }

            if cfg.stop_on_first && hit_cex {
                break;
            }
        }
    }

    if let Some(ref out_path) = cfg.near_miss_out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
        }
        let scored: Vec<ScoredCandidate> = population
            .iter()
            .take(cfg.top_k_save)
            .map(|ind| ScoredCandidate {
                fitness: ind.fitness,
                instance: InstanceJson::from_parts(ind.name.clone(), &ind.ps, &ind.t0, &ind.t1),
                report: ind.report.clone(),
            })
            .collect();
        let json = serde_json::to_string_pretty(&scored).map_err(|e| e.to_string())?;
        fs::write(out_path, json).map_err(|e| e.to_string())?;
    }

    Ok(SearchSummary {
        evaluated: counters.total_eval,
        nontrivial_checked: counters.total_checked,
        natural_breaks_happy: counters.total_nat,
        can_force_happy_break: counters.total_force,
        can_force_long_happy_break: counters.total_long,
        budget_exceeded: counters.total_budget,
        counterexamples_found: counters.total_cex,
        witness_paths,
        ell_hist: counters.ell_hist,
        top_fitness: population.first().map(|x| x.fitness).unwrap_or(0.0),
        elapsed_secs: start.elapsed().as_secs_f64(),
    })
}

/// Campaign 6B **Double-Concave-Fan Zipper** Parametric Generator (`#76`):
/// Lifts `#75`'s Double-Sided Degree Pumping mechanism directly into a Conjecture 3 attack:
/// - Happy edge `h = (u_0, l_0)`, pivot `a` on right, splitter `b` on left (`Q_0 = (l_0, a, u_0, b)` empty convex).
/// - Upper chain `U = (u_0..u_k)` & lower chain `L = (l_0..l_k)` strictly CONCAVE toward `a`
///   (blocking pre-flipping of `(a, u_1..u_{k-1})` & `(a, l_1..l_{k-1})` in `T_0`!), yet strictly
///   peelable at 2 edges/round once `u_0 l_0 -> a b` splits `Δ(a, u_0, l_0)`.
/// - Locks `(u_0, l_0)`, `(a, u_k)`, `(a, l_k)` as happy edges and adds `0..=4` left clearing vertices.
/// - Generates `T_1` via (a) explicit zipper-peel + pipelined-clear synthesis, (b) sealed `Δ(a, u_k, l_k)`
///   anti-correlated cross-channel triangulation, or (c) high-crossing anti-correlated target.
pub fn sample_zipper_instance(
    k: usize,
    rng: &mut impl Rng,
) -> Option<(String, PointSet, Triangulation, Triangulation)> {
    let ku = k.clamp(3, 9);
    // Allow both symmetric (ku, ku) and asymmetric (ku, ku-1) / (ku, ku+1) zippers to probe minimal n = 11..16!
    let kl = match rng.gen_range(0..10) {
        0..=5 => ku,
        6..=8 => ku.saturating_sub(1).max(3),
        _ => (ku + 1).min(9),
    };
    for _attempt in 0..30 {
        let y0 = rng.gen_range(850..=1500i64);
        // Include both close-b (b very close to u0 l0 -> easier clearing!) and medium-b placements
        let bx = if rng.gen_bool(0.55) {
            rng.gen_range(120..=360i64)
        } else {
            rng.gen_range(360..=780i64)
        };
        let xk = rng.gen_range(1500..=2600i64);
        let ax = xk + rng.gen_range(450..=1200i64);

        let slope_u = rng.gen_range(20..=150i64);
        let curve_u = rng.gen_range(22..=110i64);
        let slope_l = rng.gen_range(20..=150i64);
        let curve_l = rng.gen_range(22..=110i64);

        let mut pts: Vec<Point> = Vec::with_capacity(ku + kl + 10);
        // 0 = a (right pivot), 1 = b (left splitter)
        let pa = Point::new(ax, rng.gen_range(-35..=35));
        let pb = Point::new(-bx, rng.gen_range(-35..=35));
        pts.push(pa);
        pts.push(pb);

        // Upper chain U: indices 2 ..= 2 + ku (u_0 .. u_ku)
        let u_start = 2usize;
        for i in 0..=ku {
            let x = (xk * (i as i64)) / (ku as i64) + if i == 0 { 0 } else { rng.gen_range(-12..=12) };
            let y = y0 + (slope_u * x) / 1000 + (curve_u * x * x) / 1_000_000 + rng.gen_range(-6..=6);
            pts.push(Point::new(x, y));
        }

        // Lower chain L: indices u_start + ku + 1 ..= u_start + ku + 1 + kl (l_0 .. l_kl)
        let l_start = u_start + ku + 1;
        for i in 0..=kl {
            let x = (xk * (i as i64)) / (kl as i64) + if i == 0 { 0 } else { rng.gen_range(-12..=12) };
            let y = -(y0 + (slope_l * x) / 1000 + (curve_l * x * x) / 1_000_000) + rng.gen_range(-6..=6);
            pts.push(Point::new(x, y));
        }

        // Verify strict concavity of U & L toward a AND strict peelability from b!
        let mut geom_ok = true;
        for i in 1..ku {
            if orient2d(pts[u_start + i - 1], pts[u_start + i], pts[u_start + i + 1]) <= 0 {
                geom_ok = false;
                break;
            }
        }
        for i in 1..kl {
            if orient2d(pts[l_start + i - 1], pts[l_start + i], pts[l_start + i + 1]) >= 0 {
                geom_ok = false;
                break;
            }
        }
        for i in 0..ku {
            let ui = pts[u_start + i];
            let ui1 = pts[u_start + i + 1];
            if orient2d(pb, pa, ui1) <= 0
                || orient2d(pa, ui1, ui) <= 0
                || orient2d(ui1, ui, pb) <= 0
                || orient2d(ui, pb, pa) <= 0
            {
                geom_ok = false;
                break;
            }
        }
        for i in 0..kl {
            let li = pts[l_start + i];
            let li1 = pts[l_start + i + 1];
            if orient2d(pb, li, li1) <= 0
                || orient2d(li, li1, pa) <= 0
                || orient2d(li1, pa, pb) <= 0
                || orient2d(pa, pb, li) <= 0
            {
                geom_ok = false;
                break;
            }
        }
        if !geom_ok {
            continue;
        }

        // Heavy bias toward ZERO extra vertices (55%) so we hit minimum possible n = ku + kl + 4!
        let extra_left = if rng.gen_bool(0.55) {
            0usize
        } else {
            rng.gen_range(1..=3usize)
        };
        let extra_right = if rng.gen_bool(0.80) { 0usize } else { 1usize };
        for c in 0..extra_left {
            for _ in 0..20 {
                let cand = match c % 4 {
                    0 => Point::new(-bx - rng.gen_range(180..=700), rng.gen_range(180..=1100)),
                    1 => Point::new(-bx - rng.gen_range(180..=700), -rng.gen_range(180..=1100)),
                    2 => Point::new(-bx - rng.gen_range(400..=1000), rng.gen_range(-240..=240)),
                    _ => Point::new(-rng.gen_range(50..=(bx - 30).max(60)), rng.gen_range(-y0 + 180..=y0 - 180)),
                };
                let mut tmp = pts.clone();
                tmp.push(cand);
                let wi = tmp.len() - 1;
                if point_in_or_on_triangle(&tmp, 1, l_start, u_start, wi) {
                    continue;
                }
                if check_general_position(&tmp).is_ok() {
                    pts.push(cand);
                    break;
                }
            }
        }
        for _ in 0..extra_right {
            for _ in 0..15 {
                let cand = Point::new(ax + rng.gen_range(300..=850), rng.gen_range(-600..=600));
                let mut tmp = pts.clone();
                tmp.push(cand);
                if check_general_position(&tmp).is_ok() {
                    pts.push(cand);
                    break;
                }
            }
        }

        let Ok(ps) = PointSet::new(pts) else {
            continue;
        };
        let u0 = u_start;
        let l0 = l_start;
        let uk = u_start + ku;
        let lk = l_start + kl;
        if !is_empty_convex_quad(&ps.points, u0, l0, 0, 1) {
            continue;
        }

        // Build T_0 forcing fan from a + chains U, L + happy edge h=(u0,l0) + (b,u0),(b,l0)
        let h_edge = ps.edge_idx(u0, l0);
        let lock_auk = ps.edge_idx(0, uk);
        let lock_alk = ps.edge_idx(0, lk);
        let mut t0_forced = vec![h_edge, ps.edge_idx(1, u0), ps.edge_idx(1, l0)];
        for i in 0..=ku {
            t0_forced.push(ps.edge_idx(0, u_start + i));
        }
        for i in 0..=kl {
            t0_forced.push(ps.edge_idx(0, l_start + i));
        }
        for i in 0..ku {
            t0_forced.push(ps.edge_idx(u_start + i, u_start + i + 1));
        }
        for i in 0..kl {
            t0_forced.push(ps.edge_idx(l_start + i, l_start + i + 1));
        }
        let Ok(t0) = random_triangulation_with_forced(&ps, &t0_forced, rng) else {
            continue;
        };

        let mode = rng.gen_range(0..100);
        if mode < 50 {
            // Mode A: Execute exact Double-Concave-Fan Zipper Free Path + Greedy Parallel Clearing!
            let mut cur = t0.clone();
            let mut locked = vec![false; ps.num_edges()];
            locked[lock_auk] = true;
            locked[lock_alk] = true;
            for i in 0..ku {
                locked[ps.edge_idx(u_start + i, u_start + i + 1)] = true;
            }
            for i in 0..kl {
                locked[ps.edge_idx(l_start + i, l_start + i + 1)] = true;
            }
            let Some(&fl0) = ps.flips_removing[h_edge]
                .iter()
                .find(|&&idx| ps.flips[idx].new_edge == ps.edge_idx(0, 1))
            else {
                continue;
            };
            let Ok(next0) = apply_parallel_flip(&ps, &cur, &[fl0]) else {
                continue;
            };
            cur = next0;
            let kmax = ku.max(kl);
            let mut peel_ok = true;
            for step in 0..kmax {
                let mut fls = Vec::new();
                if step < ku {
                    let eu = ps.edge_idx(0, u_start + step);
                    let nu = ps.edge_idx(1, u_start + step + 1);
                    if let Some(fu) = ps.flips_removing[eu].iter().copied().find(|&idx| ps.flips[idx].new_edge == nu) {
                        fls.push(fu);
                    } else {
                        peel_ok = false;
                        break;
                    }
                }
                if step < kl {
                    let el = ps.edge_idx(0, l_start + step);
                    let nl = ps.edge_idx(1, l_start + step + 1);
                    if let Some(fl) = ps.flips_removing[el].iter().copied().find(|&idx| ps.flips[idx].new_edge == nl) {
                        fls.push(fl);
                    } else {
                        peel_ok = false;
                        break;
                    }
                }
                if step >= 1 && rng.gen_bool(0.65) {
                    let mut used: HashSet<[usize; 3]> = HashSet::new();
                    for &fi in &fls {
                        used.insert(ps.flips[fi].triangles[0]);
                        used.insert(ps.flips[fi].triangles[1]);
                    }
                    let cands = valid_unit_flips_in(&ps, &cur, Some(&locked));
                    for fl_idx in cands {
                        let f = ps.flips[fl_idx];
                        if f.old_edge == ps.edge_idx(0, 1) || f.new_edge == h_edge {
                            continue;
                        }
                        if ps.crosses(f.old_edge, h_edge) && !ps.crosses(f.new_edge, h_edge) {
                            if !used.contains(&f.triangles[0]) && !used.contains(&f.triangles[1]) {
                                used.insert(f.triangles[0]);
                                used.insert(f.triangles[1]);
                                fls.push(fl_idx);
                            }
                        }
                    }
                }
                let Ok(nxt) = apply_parallel_flip(&ps, &cur, &fls) else {
                    peel_ok = false;
                    break;
                };
                cur = nxt;
            }
            if !peel_ok {
                continue;
            }
            let ab = ps.edge_idx(0, 1);
            let uklk = ps.edge_idx(uk, lk);
            if let Some(&fab) = ps.flips_removing[ab].iter().find(|&&idx| ps.flips[idx].new_edge == uklk) {
                if let Ok(nxt) = apply_parallel_flip(&ps, &cur, &[fab]) {
                    cur = nxt;
                }
            }
            for _ in 0..(kmax + 4) {
                if cur.has_edge(h_edge) {
                    break;
                }
                let cands = valid_unit_flips_in(&ps, &cur, Some(&locked));
                let mut scored: Vec<(i64, usize)> = Vec::new();
                for fl_idx in cands {
                    let f = ps.flips[fl_idx];
                    if f.old_edge == uklk {
                        continue;
                    }
                    let sc = if f.new_edge == h_edge {
                        2000
                    } else if ps.crosses(f.old_edge, h_edge) && !ps.crosses(f.new_edge, h_edge) {
                        500 + rng.gen_range(0..=10)
                    } else if ps.crosses(f.old_edge, h_edge) && ps.crosses(f.new_edge, h_edge) {
                        120 + rng.gen_range(0..=10)
                    } else {
                        rng.gen_range(-2..=15)
                    };
                    if sc > 0 {
                        scored.push((sc, fl_idx));
                    }
                }
                scored.sort_by(|a, b| b.0.cmp(&a.0));
                let fls = select_disjoint_parallel_flips(&ps, &scored, 10);
                if fls.is_empty() {
                    break;
                }
                if let Ok(nxt) = apply_parallel_flip(&ps, &cur, &fls) {
                    cur = nxt;
                } else {
                    break;
                }
            }
            if cur.has_edge(h_edge) && cur.has_edge(lock_auk) && cur.has_edge(lock_alk) && cur != t0 {
                return Some((format!("zipper_synth_k{}_{}_n{}", ku, kl, ps.n), ps, t0, cur));
            }
        }

        // Mode B/C: Sealed Δ(a, u_ku, l_kl) + either zig-zag cross-corridor or random/anti-correlated T_1!
        let mut t1_forced = vec![h_edge, lock_auk, lock_alk, ps.edge_idx(uk, lk)];
        for i in 0..ku {
            t1_forced.push(ps.edge_idx(u_start + i, u_start + i + 1));
        }
        for i in 0..kl {
            t1_forced.push(ps.edge_idx(l_start + i, l_start + i + 1));
        }
        if mode < 75 {
            if let Ok(t1) = anti_correlated_triangulation(&ps, &t1_forced, &t0, rng) {
                if t1 != t0 {
                    return Some((format!("zipper_seal_k{}_{}_n{}", ku, kl, ps.n), ps, t0, t1));
                }
            }
        } else if let Ok(t1) = random_triangulation_with_forced(&ps, &t1_forced, rng) {
            if t1 != t0 {
                return Some((format!("zipper_rand_k{}_{}_n{}", ku, kl, ps.n), ps, t0, t1));
            }
        }
    }
    None
}

#[derive(Debug, Clone)]
pub struct ZipperCampaignConfig {
    pub k_min: usize,
    pub k_max: usize,
    pub sweep_trials: usize,
    pub max_secs: u64,
    pub seed: u64,
    pub extra_seeds: Vec<PathBuf>,
    pub artifacts_dir: PathBuf,
    pub near_miss_out: Option<PathBuf>,
    pub budget: SolveBudget,
}

/// Campaign 6B: Focused 12-thread Double-Concave-Fan Zipper sweep + core-guided evolution (`#76`).
/// Immediately stops & freezes `artifacts/witness_raw_<ts>_zipper_c6b.json` on FIRST counterexample!
pub fn run_zipper_campaign(cfg: &ZipperCampaignConfig) -> Result<SearchSummary, String> {
    let start = Instant::now();
    let sweep_budget_secs = (cfg.max_secs / 2).max(20);
    let opts = EvalOptions {
        max_ell: 20,
        min_ell_for_happy_check: 6,
        probe_happy_affinity: true,
        probe_core_and_crit: true,
        include_witness: false,
        budget: cfg.budget,
    };

    let found_flag = AtomicBool::new(false);
    let evaluated = AtomicUsize::new(0);
    let checked = AtomicUsize::new(0);
    let long_breaks = AtomicUsize::new(0);
    let core_hits = AtomicUsize::new(0);
    let crit_nt_hits = AtomicUsize::new(0);
    let unent_hits = AtomicUsize::new(0);
    let cex_count = AtomicUsize::new(0);
    let budget_hits = AtomicUsize::new(0);
    let witnesses: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let top_zippers: Mutex<Vec<ScoredCandidate>> = Mutex::new(Vec::new());
    let ell_hist_atomic: Vec<AtomicUsize> = (0..21).map(|_| AtomicUsize::new(0)).collect();

    // Stage 1: High-throughput parallel sweep of parametric Double-Concave-Fan Zippers (k = k_min..=k_max)
    let chunk = 128usize;
    let mut off = 0usize;
    while off < cfg.sweep_trials
        && !found_flag.load(Ordering::Relaxed)
        && start.elapsed().as_secs() < sweep_budget_secs
    {
        let end = (off + chunk).min(cfg.sweep_trials);
        (off..end).into_par_iter().for_each(|ti| {
            if found_flag.load(Ordering::Relaxed) || start.elapsed().as_secs() >= sweep_budget_secs {
                return;
            }
            let mut rng = StdRng::seed_from_u64(
                cfg.seed.wrapping_add((ti as u64).wrapping_mul(0x9E3779B97F4A7C15)),
            );
            let k = if cfg.k_min == cfg.k_max {
                cfg.k_min
            } else {
                rng.gen_range(cfg.k_min..=cfg.k_max)
            };
            let Some((name, ps, t0, t1)) = sample_zipper_instance(k, &mut rng) else {
                return;
            };
            let Ok(rep) = evaluate_instance(&ps, &t0, &t1, opts) else {
                return;
            };
            evaluated.fetch_add(1, Ordering::Relaxed);
            if let Some(ell) = rep.ell_free {
                ell_hist_atomic[ell.min(20)].fetch_add(1, Ordering::Relaxed);
            }
            if rep.budget_exceeded {
                budget_hits.fetch_add(1, Ordering::Relaxed);
            }
            if !rep.skipped_trivial && rep.ell_free.unwrap_or(0) >= 6 {
                checked.fetch_add(1, Ordering::Relaxed);
            }
            if rep.can_force_long_happy_break {
                long_breaks.fetch_add(1, Ordering::Relaxed);
            }
            if rep.core_exists {
                core_hits.fetch_add(1, Ordering::Relaxed);
            }
            if rep.crit_nontriv > 0 {
                crit_nt_hits.fetch_add(1, Ordering::Relaxed);
            }
            if rep.crit_unentailed > 0 {
                unent_hits.fetch_add(1, Ordering::Relaxed);
            }
            if rep.is_counterexample {
                cex_count.fetch_add(1, Ordering::Relaxed);
                if let Ok(p) = freeze_witness(&cfg.artifacts_dir, "zipper_c6b", &ps, &t0, &t1, &rep) {
                    witnesses.lock().unwrap().push(p.display().to_string());
                }
                found_flag.store(true, Ordering::Relaxed);
            }
            let fit = compute_fitness(&rep);
            if fit > 100.0 {
                let mut arch = top_zippers.lock().unwrap();
                if arch.len() < 120 || fit > arch.last().map(|x| x.fitness).unwrap_or(-1e9) {
                    arch.push(ScoredCandidate {
                        fitness: fit,
                        instance: InstanceJson::from_parts(format!("{}_{}", name, ti), &ps, &t0, &t1),
                        report: rep,
                    });
                    arch.sort_by(|a, b| b.fitness.total_cmp(&a.fitness));
                    arch.truncate(60);
                }
            }
        });
        off = end;
    }

    let z_arch = top_zippers.into_inner().unwrap();
    println!(
        "[zipper-sweep {:>5.1}s] eval={} checked(ell>=6)={} long5={} core={} c_nt={} unent={} bdg={} cex={} top_fit={:.1}",
        start.elapsed().as_secs_f64(),
        evaluated.load(Ordering::Relaxed),
        checked.load(Ordering::Relaxed),
        long_breaks.load(Ordering::Relaxed),
        core_hits.load(Ordering::Relaxed),
        crit_nt_hits.load(Ordering::Relaxed),
        unent_hits.load(Ordering::Relaxed),
        budget_hits.load(Ordering::Relaxed),
        cex_count.load(Ordering::Relaxed),
        z_arch.first().map(|x| x.fitness).unwrap_or(0.0),
    );

    if found_flag.load(Ordering::Relaxed) {
        let ell_hist: Vec<usize> = ell_hist_atomic.into_iter().map(|a| a.into_inner()).collect();
        return Ok(SearchSummary {
            evaluated: evaluated.load(Ordering::Relaxed),
            nontrivial_checked: checked.load(Ordering::Relaxed),
            natural_breaks_happy: core_hits.load(Ordering::Relaxed),
            can_force_happy_break: crit_nt_hits.load(Ordering::Relaxed),
            can_force_long_happy_break: long_breaks.load(Ordering::Relaxed),
            budget_exceeded: budget_hits.load(Ordering::Relaxed),
            counterexamples_found: cex_count.load(Ordering::Relaxed),
            witness_paths: witnesses.into_inner().unwrap(),
            ell_hist,
            top_fitness: 1_000_000_000.0,
            elapsed_secs: start.elapsed().as_secs_f64(),
        });
    }

    // Write intermediate top zippers to temp seed file & run Stage 2 Evolution for remaining time!
    let tmp_zipper_seeds = cfg.artifacts_dir.join("zipper_c6b_stage1_seeds.json");
    fs::create_dir_all(&cfg.artifacts_dir).map_err(|e| e.to_string())?;
    fs::write(
        &tmp_zipper_seeds,
        serde_json::to_string_pretty(&z_arch).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;

    let rem_secs = cfg.max_secs.saturating_sub(start.elapsed().as_secs()).max(10);
    let mut all_seeds = vec![tmp_zipper_seeds];
    all_seeds.extend(cfg.extra_seeds.clone());

    let evo_cfg = EvolveConfig {
        n_min: 10,
        n_max: 28,
        min_ell: 6,
        max_secs: Some(rem_secs),
        generations: 500,
        pop_size: 48,
        children_per_gen: 168,
        seed: cfg.seed.wrapping_add(7777),
        seeds_input: all_seeds,
        artifacts_dir: cfg.artifacts_dir.clone(),
        near_miss_out: cfg.near_miss_out.clone(),
        top_k_save: 40,
        stop_on_first: true,
        budget: cfg.budget,
    };
    let mut evo_sum = run_evolve(&evo_cfg)?;
    // Merge totals cleanly
    evo_sum.evaluated += evaluated.load(Ordering::Relaxed);
    evo_sum.nontrivial_checked += checked.load(Ordering::Relaxed);
    evo_sum.can_force_long_happy_break += long_breaks.load(Ordering::Relaxed);
    evo_sum.budget_exceeded += budget_hits.load(Ordering::Relaxed);
    evo_sum.counterexamples_found += cex_count.load(Ordering::Relaxed);
    let mut w = witnesses.into_inner().unwrap();
    w.extend(evo_sum.witness_paths);
    evo_sum.witness_paths = w;
    for (i, a) in ell_hist_atomic.into_iter().enumerate() {
        if i < evo_sum.ell_hist.len() {
            evo_sum.ell_hist[i] += a.into_inner();
        }
    }
    evo_sum.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(evo_sum)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_insert_interior_point_preserves_valid_triangulations_and_happy_edges() {
        let mut rng = StdRng::seed_from_u64(777);
        let ps = sample_structured_point_set(8, &mut rng);
        let (t0, t1) = sample_high_distance_pair(&ps, 1, 2, &mut rng).unwrap();
        let happy_before = t0.interior_happy_edges(&t1, &ps);
        let (ps2, t0_2, t1_2) = mutate_insert_interior_point(&ps, &t0, &t1, &mut rng).unwrap();
        assert_eq!(ps2.n, ps.n + 1);
        assert!(ps2.verify_triangulation(&t0_2.edges).is_ok());
        assert!(ps2.verify_triangulation(&t1_2.edges).is_ok());
        for h in happy_before {
            let (u, v) = ps.edges[h];
            let h2 = ps2.edge_idx(u, v);
            assert!(t0_2.has_edge(h2) && t1_2.has_edge(h2));
        }
    }

    #[test]
    fn test_small_sweep_and_evolve_smoke() {
        let cfg = SweepConfig {
            n_min: 10,
            n_max: 12,
            trials: 16,
            min_ell: 5,
            max_secs: Some(30),
            seed: 99,
            seeds_input: vec![],
            perturbations_per_seed: 0,
            artifacts_dir: PathBuf::from("/tmp/rh_test_artifacts"),
            near_miss_out: None,
            top_k: 5,
            stop_on_first: true,
            budget: SolveBudget::search_default(),
        };
        let summary = run_sweep(&cfg).unwrap();
        assert!(summary.evaluated > 0);
    }

    #[test]
    fn test_quad_block_mutation_validity() {
        let mut rng = StdRng::seed_from_u64(2026);
        let opts = EvalOptions {
            max_ell: 12,
            min_ell_for_happy_check: 5,
            probe_happy_affinity: true,
            probe_core_and_crit: true,
            include_witness: false,
            budget: SolveBudget::search_default(),
        };
        let mut tested = 0usize;
        for _ in 0..200 {
            let ps = sample_structured_point_set(14, &mut rng);
            let Some((t0, t1)) = sample_high_distance_pair(&ps, 1, 3, &mut rng) else {
                continue;
            };
            let Ok(rep) = evaluate_instance(&ps, &t0, &t1, opts) else {
                continue;
            };
            if let Some(ell) = rep.ell_free {
                if ell >= 5 && rep.can_force_happy_break {
                    if let Some((ps2, t0_2, t1_2)) =
                        mutate_quad_block(&ps, &t0, &t1, ell, 16, SolveBudget::search_default(), &mut rng)
                    {
                        assert!(ps2.verify_triangulation(&t0_2.edges).is_ok());
                        assert!(ps2.verify_triangulation(&t1_2.edges).is_ok());
                        assert!(!t0_2.interior_happy_edges(&t1_2, &ps2).is_empty());
                        tested += 1;
                        if tested >= 3 {
                            break;
                        }
                    }
                }
            }
        }
        assert!(tested >= 1, "Expected quad-block mutation to succeed on at least one ell>=5 shell");
    }

    #[test]
    fn test_combinatorial_fingerprint_ignores_order_type_preserving_scale() {
        let mut rng = StdRng::seed_from_u64(1337);
        let ps1 = sample_structured_point_set(10, &mut rng);
        let (t0_1, t1_1) = sample_high_distance_pair(&ps1, 1, 2, &mut rng).unwrap();
        let scaled_pts: Vec<Point> = ps1
            .points
            .iter()
            .map(|p| Point::new(p.x * 3 + 17, p.y * 3 - 11))
            .collect();
        let ps2 = PointSet::new(scaled_pts).unwrap();
        let t0_2 = Triangulation::from_raw_edges(&ps2, &t0_1.to_raw_edges(&ps1)).unwrap();
        let t1_2 = Triangulation::from_raw_edges(&ps2, &t1_1.to_raw_edges(&ps1)).unwrap();
        assert_eq!(
            instance_fingerprint(&ps1, &t0_1, &t1_1),
            instance_fingerprint(&ps2, &t0_2, &t1_2)
        );
    }

    #[test]
    fn test_break_cross_restore_constructor() {
        let mut rng = StdRng::seed_from_u64(4242);
        let mut built = 0usize;
        for _ in 0..80 {
            let ps = sample_structured_point_set(12, &mut rng);
            if let Some((t0, t1, states, flips)) = sample_break_cross_restore(&ps, 6, &mut rng) {
                assert!(flips.len() >= 5);
                assert!(verify_parallel_path(&ps, &states, &flips, &t0, &t1, false).is_ok());
                assert!(!t0.interior_happy_edges(&t1, &ps).is_empty());
                built += 1;
                if built >= 3 {
                    break;
                }
            }
        }
        assert!(built >= 1, "Expected Break-Cross-Restore constructor to synthesize >=1 valid path");
    }

    #[test]
    fn test_reflex_sleeve_generator_unlock_property() {
        let mut rng = StdRng::seed_from_u64(314159);
        let mut ok = 0usize;
        for _ in 0..20 {
            let Some((ps, anchors)) = sample_reflex_sleeve_point_set(10, &mut rng) else {
                continue;
            };
            assert!(ps.is_non_convex());
            // Verify strict double reflex-unlock geometry:
            // orient2d(v, a, x) < 0 and orient2d(u, b, y) < 0, yet (u,b,a,x), (v,a,b,y), (x,b,y,a) empty convex!
            let p = &ps.points;
            assert!(orient2d(p[1], p[2], p[4]) < 0, "Expected reflex corner at a relative to (v,a,x)");
            assert!(orient2d(p[0], p[3], p[5]) < 0, "Expected reflex corner at b relative to (u,b,y)");
            assert!(is_empty_convex_quad(p, 0, 1, 2, 3));
            assert!(is_empty_convex_quad(p, 0, 2, 3, 4));
            assert!(is_empty_convex_quad(p, 1, 3, 2, 5));
            assert!(is_empty_convex_quad(p, 2, 3, 4, 5));
            // Verify anchors complete cleanly to a valid T0
            let t0 = random_triangulation_with_forced(&ps, &anchors, &mut rng).unwrap();
            assert!(ps.verify_triangulation(&t0.edges).is_ok());
            ok += 1;
        }
        assert!(ok >= 10, "Expected reflex-sleeve generator to succeed reliably, got {}", ok);
    }

    #[test]
    fn test_dpd_constructor_hits_chi_ge4_and_detachment() {
        let mut rng = StdRng::seed_from_u64(20261126);
        let mut valid = 0usize;
        let mut chi4 = 0usize;
        let mut detached = 0usize;
        let mut reflex_unlocks = 0usize;
        for i in 0..160 {
            let n = 8 + (i % 9);
            let target_l = 6 + (i % 4);
            let (ps, anc) = if i % 2 == 0 {
                if let Some((rs_ps, a)) = sample_reflex_sleeve_point_set(n, &mut rng) {
                    (rs_ps, Some(a))
                } else {
                    (sample_structured_point_set(n, &mut rng), None)
                }
            } else {
                (sample_structured_point_set(n, &mut rng), None)
            };
            if let Some(dpd) = sample_dpd_path(&ps, anc.as_deref(), target_l, &mut rng) {
                assert!(dpd.step_flips.len() >= 6);
                assert!(dpd.max_consec >= 5);
                assert!(
                    verify_parallel_path(&ps, &dpd.states, &dpd.step_flips, &dpd.t0, &dpd.t_target, false)
                        .is_ok()
                );
                valid += 1;
                if dpd.chi_max >= 4 {
                    chi4 += 1;
                }
                if dpd.fully_detached {
                    detached += 1;
                }
                if dpd.has_reflex_unlock {
                    reflex_unlocks += 1;
                }
            }
        }
        assert!(valid >= 20, "Expected >=20 valid DPD paths, got {}", valid);
        assert!(chi4 >= 5, "Expected >=5 DPD paths hitting chi_max >= 4, got {}", chi4);
        assert!(detached >= 3, "Expected >=3 fully detached DPD paths, got {}", detached);
        assert!(reflex_unlocks >= 10, "Expected >=10 reflex-unlock DPD paths, got {}", reflex_unlocks);
    }

    #[test]
    fn test_deep_nested_shell_and_folded_hairpin_generators() {
        let mut rng = StdRng::seed_from_u64(20261127);
        let mut nest_ok = 0usize;
        let mut hpin_ok = 0usize;
        let mut dpd_large_ok = 0usize;
        for &n in &[15usize, 18, 21, 24, 28, 32] {
            let (ns, ns_anc) = sample_deep_nested_shell(n, &mut rng)
                .expect("sample_deep_nested_shell should succeed");
            assert_eq!(ns.n, n);
            assert!(ns.hull.len() == 3 || ns.hull.len() == 4, "Expected h=3..4, got {}", ns.hull.len());
            let t0 = random_triangulation_with_forced(&ns, &ns_anc, &mut rng).unwrap();
            assert!(ns.verify_triangulation(&t0.edges).is_ok());
            nest_ok += 1;

            let (hp, hp_anc) = sample_folded_hairpin(n, &mut rng)
                .expect("sample_folded_hairpin should succeed");
            assert_eq!(hp.n, n);
            assert!(hp.hull.len() <= 5, "Expected hairpin h<=5, got {}", hp.hull.len());
            assert!(!hp_anc.is_empty(), "Expected non-empty spine wall anchors");
            let t0_hp = random_triangulation_with_forced(&hp, &hp_anc, &mut rng).unwrap();
            assert!(hp.verify_triangulation(&t0_hp.edges).is_ok());
            hpin_ok += 1;

            if let Some(dpd) = sample_dpd_path(&hp, Some(&hp_anc), 10, &mut rng) {
                assert!(dpd.step_flips.len() >= 6);
                assert!(dpd.max_consec >= 5);
                dpd_large_ok += 1;
            }
        }
        assert_eq!(nest_ok, 6);
        assert_eq!(hpin_ok, 6);
        assert!(dpd_large_ok >= 3, "Expected >=3 valid DPD paths on large folded hairpins, got {}", dpd_large_ok);
    }

    #[test]
    fn test_double_concave_fan_zipper_generator() {
        let mut rng = StdRng::seed_from_u64(2026112766);
        let mut built = 0usize;
        for &k in &[3usize, 4, 5, 6] {
            let (name, ps, t0, t1) = sample_zipper_instance(k, &mut rng)
                .expect("sample_zipper_instance should build valid zipper");
            assert!(name.starts_with("zipper_"));
            assert!(ps.verify_triangulation(&t0.edges).is_ok());
            assert!(ps.verify_triangulation(&t1.edges).is_ok());
            let ih = t0.interior_happy_edges(&t1, &ps);
            assert!(ih.len() >= 1, "Expected >=1 interior happy edge in zipper");
            built += 1;
        }
        assert_eq!(built, 4);
    }
}
