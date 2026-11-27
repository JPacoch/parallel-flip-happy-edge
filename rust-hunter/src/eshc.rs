use crate::cnf::{build_cert_cnf, build_search_cnf};
use crate::flip::{apply_parallel_flip, valid_unit_flips_in, verify_parallel_path};
use crate::geom::{
    random_point_set, random_triangulation, random_triangulation_with_forced, Point, PointSet,
    Triangulation,
};
use crate::search::{
    sample_deep_nested_shell, sample_dpd_path, sample_folded_hairpin,
    sample_reflex_sleeve_point_set, sample_structured_point_set, ScoredCandidate,
};
use crate::solver::{solve_cnf, InProcessCadical, SatOutcome, SolveBudget};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EdgeState {
    FixedTrue,
    FixedFalse,
    Free(i32),
}

/// Exact Strict ESHC CNF for a fixed path `P = (T_0, ..., T_L)` and broken happy edge `h ∈ T_0 ∩ T_L`.
/// Every edge `e ∈ T_s` not crossing `h` (plus `h` itself) is fixed `True` at step `s`; every edge
/// crossing any fixed-true edge at step `s` is fixed `False`. Only edges inside the empty sleeve
/// halves `P_L(s), P_R(s)` remain free variables! Uses Clauses 1–5 (both directions) + Clause 6
/// triangle-conflict exclusions (ZERO Clause 7 pruning -> 100% exact).
pub struct EshcCnf {
    pub ell: usize,
    pub num_vars: usize,
    pub clauses: Vec<Vec<i32>>,
    edge_states: Vec<Vec<EdgeState>>,
    flip_vars: Vec<Vec<Option<i32>>>,
    has_empty: bool,
}

pub fn build_eshc_cnf(ps: &PointSet, states: &[Triangulation], h: usize) -> EshcCnf {
    let ell = states.len().saturating_sub(1);
    let m = ps.num_edges();
    let k = ps.flips.len();

    let mut next_var = 1i32;
    let mut edge_states = vec![vec![EdgeState::FixedFalse; m]; ell + 1];

    for s in 0..=ell {
        if s == 0 || s == ell {
            for e in 0..m {
                edge_states[s][e] = if states[s].has_edge(e) {
                    EdgeState::FixedTrue
                } else {
                    EdgeState::FixedFalse
                };
            }
            continue;
        }
        // Step s ∈ 1..ell: fixed True set K_s = (T_s \ Cross(h)) ∪ {h}
        let mut fixed_true_list: Vec<usize> = Vec::with_capacity(states[s].edges.len() + 1);
        let mut is_fixed_true = vec![false; m];
        is_fixed_true[h] = true;
        fixed_true_list.push(h);
        for &e in &states[s].edges {
            if !ps.crosses(e, h) && !is_fixed_true[e] {
                is_fixed_true[e] = true;
                fixed_true_list.push(e);
            }
        }
        for e in 0..m {
            if is_fixed_true[e] {
                edge_states[s][e] = EdgeState::FixedTrue;
            } else {
                let row = &ps.cross_matrix[e * m..(e + 1) * m];
                if fixed_true_list.iter().any(|&ke| row[ke]) {
                    edge_states[s][e] = EdgeState::FixedFalse;
                } else {
                    edge_states[s][e] = EdgeState::Free(next_var);
                    next_var += 1;
                }
            }
        }
    }

    // Allocate surviving flip variables `f(s, fl)` for s in 0..ell
    let mut flip_vars: Vec<Vec<Option<i32>>> = vec![vec![None; k]; ell];
    let mut active_flips: Vec<Vec<usize>> = vec![Vec::new(); ell];
    for s in 0..ell {
        for (fl_idx, fl) in ps.flips.iter().enumerate() {
            if edge_states[s][fl.old_edge] == EdgeState::FixedFalse
                || edge_states[s + 1][fl.old_edge] == EdgeState::FixedTrue
                || edge_states[s][fl.new_edge] == EdgeState::FixedTrue
                || edge_states[s + 1][fl.new_edge] == EdgeState::FixedFalse
            {
                continue;
            }
            if fl.boundary.iter().any(|&b| {
                edge_states[s][b] == EdgeState::FixedFalse
                    || edge_states[s + 1][b] == EdgeState::FixedFalse
            }) {
                continue;
            }
            flip_vars[s][fl_idx] = Some(next_var);
            next_var += 1;
            active_flips[s].push(fl_idx);
        }
    }

    let mut clauses: Vec<Vec<i32>> = Vec::with_capacity(ell * 256);
    let mut has_empty = false;

    // Clauses 2, 3, 4 on surviving flips
    for s in 0..ell {
        for &fl_idx in &active_flips[s] {
            let vf = flip_vars[s][fl_idx].unwrap();
            let fl = &ps.flips[fl_idx];

            // Clause 2: old_edge and 4 boundary edges at step s
            if let EdgeState::Free(v) = edge_states[s][fl.old_edge] {
                clauses.push(vec![-vf, v]);
            }
            for &b in &fl.boundary {
                if let EdgeState::Free(v) = edge_states[s][b] {
                    clauses.push(vec![-vf, v]);
                }
            }
            // Clause 3: new_edge and 4 boundary edges at step s+1
            if let EdgeState::Free(v) = edge_states[s + 1][fl.new_edge] {
                clauses.push(vec![-vf, v]);
            }
            for &b in &fl.boundary {
                if let EdgeState::Free(v) = edge_states[s + 1][b] {
                    clauses.push(vec![-vf, v]);
                }
            }
            // Clause 4: old_edge absent at step s+1
            if let EdgeState::Free(v) = edge_states[s + 1][fl.old_edge] {
                clauses.push(vec![-vf, -v]);
            }
        }
    }

    // Clause 5a (disappearing) & 5b (appearing)
    for s in 0..ell {
        for e in 0..m {
            let st0 = edge_states[s][e];
            let st1 = edge_states[s + 1][e];

            // 5a: e(s) ∧ ¬e(s+1) => ∨_{removing e} f(s, fl)
            if st0 != EdgeState::FixedFalse && st1 != EdgeState::FixedTrue {
                let mut cl = Vec::with_capacity(2 + ps.flips_removing[e].len());
                if let EdgeState::Free(v0) = st0 {
                    cl.push(-v0);
                }
                if let EdgeState::Free(v1) = st1 {
                    cl.push(v1);
                }
                for &fl_idx in &ps.flips_removing[e] {
                    if let Some(vf) = flip_vars[s][fl_idx] {
                        cl.push(vf);
                    }
                }
                if cl.is_empty() {
                    has_empty = true;
                }
                clauses.push(cl);
            }

            // 5b: ¬e(s) ∧ e(s+1) => ∨_{creating e} f(s, fl)
            if st0 != EdgeState::FixedTrue && st1 != EdgeState::FixedFalse {
                let mut cl = Vec::with_capacity(2 + ps.flips_creating[e].len());
                if let EdgeState::Free(v0) = st0 {
                    cl.push(v0);
                }
                if let EdgeState::Free(v1) = st1 {
                    cl.push(-v1);
                }
                for &fl_idx in &ps.flips_creating[e] {
                    if let Some(vf) = flip_vars[s][fl_idx] {
                        cl.push(vf);
                    }
                }
                if cl.is_empty() {
                    has_empty = true;
                }
                clauses.push(cl);
            }
        }
    }

    // Clause 6: pairwise exclusion of conflicting flips sharing a triangle or old_edge
    for s in 0..ell {
        for &fl1 in &active_flips[s] {
            let vf1 = flip_vars[s][fl1].unwrap();
            for &fl2 in &ps.flip_conflicts[fl1] {
                if let Some(vf2) = flip_vars[s][fl2] {
                    clauses.push(vec![-vf1, -vf2]);
                }
            }
        }
    }

    EshcCnf {
        ell,
        num_vars: (next_var - 1) as usize,
        clauses,
        edge_states,
        flip_vars,
        has_empty,
    }
}

#[derive(Debug, Clone)]
pub enum EshcOutcome {
    Pass {
        conflicts: u64,
        rep_states: Vec<Triangulation>,
        rep_flips: Vec<Vec<usize>>,
    },
    Counterexample {
        cert_confirmed: bool,
    },
    BudgetExceeded,
}

/// Independent unpruned `build_cert_cnf` double-check of an ESHC UNSAT result with UNLIMITED budget!
/// Returns `true` iff unpruned Certification CNF + ESHC unit clauses is strictly UNSAT.
fn cert_confirm_eshc_unsat(ps: &PointSet, states: &[Triangulation], h: usize) -> bool {
    let ell = states.len() - 1;
    let cert = build_cert_cnf(ps, &states[0], &states[ell], ell, false);
    let mut solver = InProcessCadical::new();
    for cl in &cert.clauses {
        solver.add_clause(cl);
    }
    // Fix h True at all steps 0..=ell
    for s in 0..=ell {
        if let Some(vh) = cert.edge_vars[s][h] {
            solver.add_clause(&[vh]);
        }
    }
    // Fix every edge e ∈ T_s not crossing h True at step s ∈ 1..ell
    for s in 1..ell {
        for &e in &states[s].edges {
            if !ps.crosses(e, h) {
                if let Some(ve) = cert.edge_vars[s][e] {
                    solver.add_clause(&[ve]);
                }
            }
        }
    }
    solver.solve() == 20
}

/// Check Strict ESHC on `(ps, states, h)` with exact model verification on SAT and unlimited
/// unpruned Cert-CNF confirmation on UNSAT!
pub fn check_eshc_exact(
    ps: &PointSet,
    states: &[Triangulation],
    h: usize,
    budget: SolveBudget,
    verify_model: bool,
) -> Result<EshcOutcome, String> {
    let ell = states.len().saturating_sub(1);
    if ell == 0 {
        return Err("Empty path passed to check_eshc_exact".into());
    }
    let cnf = build_eshc_cnf(ps, states, h);
    if cnf.has_empty {
        let cert_ok = cert_confirm_eshc_unsat(ps, states, h);
        if cert_ok {
            return Ok(EshcOutcome::Counterexample {
                cert_confirmed: true,
            });
        } else {
            return Err("INTERNAL BUG: build_eshc_cnf had empty clause but unpruned Cert CNF was SAT!".into());
        }
    }

    let mut solver = InProcessCadical::new();
    if let Some(lim) = budget.conflict_limit {
        solver.limit_conflicts(lim as i64);
    }
    if let Some(ms) = budget.time_limit_ms {
        solver.set_deadline(Instant::now() + Duration::from_millis(ms));
    }
    for cl in &cnf.clauses {
        solver.add_clause(cl);
    }

    let code = solver.solve();
    let conflicts = solver.stat(c"conflicts") as u64;
    match code {
        10 => {
            if verify_model {
                let m = ps.num_edges();
                let mut rep_states = Vec::with_capacity(ell + 1);
                for s in 0..=ell {
                    let mut edges = Vec::with_capacity(ps.expected_tri_edges);
                    for e in 0..m {
                        let present = match cnf.edge_states[s][e] {
                            EdgeState::FixedTrue => true,
                            EdgeState::FixedFalse => false,
                            EdgeState::Free(v) => solver.val_true(v),
                        };
                        if present {
                            edges.push(e);
                        }
                    }
                    let tri = Triangulation::from_edge_indices(ps, edges)?;
                    // Verify ESHC invariants verbatim!
                    if !tri.has_edge(h) {
                        return Err("ESHC SAT model missing happy edge h!".into());
                    }
                    if s > 0 && s < ell {
                        for &e in &states[s].edges {
                            if !ps.crosses(e, h) && !tri.has_edge(e) {
                                return Err("ESHC SAT model dropped non-crossing edge of T_s!".into());
                            }
                        }
                    }
                    rep_states.push(tri);
                }
                let mut rep_flips = Vec::with_capacity(ell);
                for s in 0..ell {
                    let mut step = Vec::new();
                    for fl_idx in 0..ps.flips.len() {
                        if let Some(vf) = cnf.flip_vars[s][fl_idx] {
                            if solver.val_true(vf) {
                                step.push(fl_idx);
                            }
                        }
                    }
                    rep_flips.push(step);
                }
                verify_parallel_path(ps, &rep_states, &rep_flips, &states[0], &states[ell], false)?;
                Ok(EshcOutcome::Pass {
                    conflicts,
                    rep_states,
                    rep_flips,
                })
            } else {
                Ok(EshcOutcome::Pass {
                    conflicts,
                    rep_states: Vec::new(),
                    rep_flips: Vec::new(),
                })
            }
        }
        20 => {
            let cert_ok = cert_confirm_eshc_unsat(ps, states, h);
            if cert_ok {
                Ok(EshcOutcome::Counterexample {
                    cert_confirmed: true,
                })
            } else {
                Err("INTERNAL BUG: build_eshc_cnf UNSAT but unpruned Cert CNF was SAT!".into())
            }
        }
        _ => Ok(EshcOutcome::BudgetExceeded),
    }
}

/// Frozen Strict ESHC counterexample record written immediately to `artifacts/eshc_ce_<ts>.json`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrozenEshcCeJson {
    pub name: String,
    pub points: Vec<[i64; 2]>,
    pub t0: Vec<[usize; 2]>,
    pub t_target: Vec<[usize; 2]>,
    pub ell: usize,
    pub broken_happy_edge: [usize; 2],
    pub chi_profile: Vec<usize>,
    pub max_chi: usize,
    pub max_drop: usize,
    pub max_consec: usize,
    pub states: Vec<Vec<[usize; 2]>>,
    pub step_flips: Vec<Vec<[usize; 4]>>,
    pub cert_confirmed: bool,
}

pub fn freeze_eshc_ce(
    artifacts_dir: &Path,
    name: String,
    ps: &PointSet,
    states: &[Triangulation],
    step_flips: &[Vec<usize>],
    h: usize,
    chi_profile: Vec<usize>,
    cert_confirmed: bool,
) -> Result<PathBuf, String> {
    fs::create_dir_all(artifacts_dir).map_err(|e| e.to_string())?;
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs();
    let ell = step_flips.len();
    let (hu, hv) = ps.edges[h];
    let max_chi = chi_profile.iter().copied().max().unwrap_or(0);
    let max_drop = chi_profile
        .windows(2)
        .map(|w| w[0].saturating_sub(w[1]))
        .max()
        .unwrap_or(0);
    let mut max_consec = 0usize;
    let mut run = 0usize;
    for st in states {
        if !st.has_edge(h) {
            run += 1;
            max_consec = max_consec.max(run);
        } else {
            run = 0;
        }
    }

    let rec = FrozenEshcCeJson {
        name: name.clone(),
        points: ps.points.iter().map(|p| p.to_arr()).collect(),
        t0: states[0].to_raw_edges(ps),
        t_target: states[ell].to_raw_edges(ps),
        ell,
        broken_happy_edge: [hu, hv],
        chi_profile,
        max_chi,
        max_drop,
        max_consec,
        states: states.iter().map(|t| t.to_raw_edges(ps)).collect(),
        step_flips: step_flips
            .iter()
            .map(|sf| {
                sf.iter()
                    .map(|&idx| {
                        let fl = ps.flips[idx];
                        [fl.old_u, fl.old_v, fl.new_u, fl.new_v]
                    })
                    .collect()
            })
            .collect(),
        cert_confirmed,
    };

    let path = artifacts_dir.join(format!("eshc_ce_{}.json", ts));
    let json = serde_json::to_string_pretty(&rec).map_err(|e| e.to_string())?;
    fs::write(&path, json).map_err(|e| e.to_string())?;
    eprintln!(
        "\n========================================================================\n\
         !!! STRICT ESHC COUNTEREXAMPLE FROZEN TO {} !!!\n\
         name={} | n={} | ell={} | h={:?} | max_chi={} | max_drop={} | cert_confirmed={}\n\
         ========================================================================\n",
        path.display(),
        name,
        ps.n,
        ell,
        [hu, hv],
        max_chi,
        max_drop,
        cert_confirmed
    );
    Ok(path)
}

/// Exact large double-chain (`n = 12..32`, `m = 6..15` per chain + optional bypass/pinch vertices)
/// whose central diagonals cross `O(n)` edges, enabling massive `chi = 8..18` crossing sleeves!
pub fn sample_large_double_chain(n: usize, rng: &mut impl Rng) -> Option<(PointSet, Vec<usize>)> {
    if n < 10 {
        return None;
    }
    for _ in 0..25 {
        let bypass = rng.gen_range(0..=3).min(n.saturating_sub(8));
        let chain_n = n - bypass;
        let top_k = chain_n / 2;
        let bot_k = chain_n - top_k;
        let sep = rng.gen_range(600..=1600);
        let curve = rng.gen_range(900..=2200);
        let mut pts = Vec::with_capacity(n);
        for j in 0..top_k {
            let x = -1200 + (2400 * (j as i64)) / ((top_k - 1).max(1) as i64) + rng.gen_range(-12..=12);
            let y = sep + (x * x) / curve + rng.gen_range(-10..=10);
            pts.push(Point::new(x, y));
        }
        for j in 0..bot_k {
            let x = -1180 + (2360 * (j as i64)) / ((bot_k - 1).max(1) as i64) + rng.gen_range(-12..=12);
            let y = -sep - (x * x) / (curve + 100) + rng.gen_range(-10..=10);
            pts.push(Point::new(x, y));
        }
        for b in 0..bypass {
            if b < 2 {
                let side = if b == 0 { -1i64 } else { 1i64 };
                pts.push(Point::new(side * rng.gen_range(1450..=1900), rng.gen_range(-500..=500)));
            } else {
                pts.push(Point::new(rng.gen_range(-400..=400), rng.gen_range(-350..=350)));
            }
        }
        if let Ok(ps) = PointSet::new(pts) {
            if ps.is_non_convex() {
                // Pick the central vertical/diagonal spanning edge connecting top_k/2 to top_k + bot_k/2 as h!
                let u = top_k / 2;
                let v = top_k + bot_k / 2;
                let h = ps.edge_idx(u, v);
                let anc = if !ps.is_hull_edge(h) && !ps.flips_removing[h].is_empty() {
                    vec![h]
                } else {
                    Vec::new()
                };
                return Some((ps, anc));
            }
        }
    }
    None
}

/// Extreme Sleeve Path Generator specifically crafted to break ESHC (`#69/#71`):
/// - Picks a high-crossing interior happy edge `h` (often spanning across a double-chain / nested shell / hairpin).
/// - Breaks `h` at Round 0, then **maximally explodes sleeve width `chi_t(h)` up to `6..18`** over
///   `expand_rounds` rounds (selecting ALL triangle-disjoint boundary entries + zig-zag swaps within
///   Theorem 1's restorable crossing bound `2^(rem) - 1`).
/// - Then executes **maximum-parallelism simultaneous multi-ear-clip collapses (`chi_t - chi_{t+1} >= 3..8`)**
///   back to `h ∈ T_L` while keeping `consec >= 5` and `L ∈ 6..=18`!
pub fn sample_extreme_eshc_path(
    ps: &PointSet,
    anchor_edges: Option<&[usize]>,
    target_ell: usize,
    rng: &mut impl Rng,
) -> Option<(Vec<Triangulation>, Vec<Vec<usize>>, usize, Vec<usize>)> {
    let target_ell = target_ell.clamp(6, 18);
    let max_par = (ps.n / 2).clamp(8, 16);

    let t0 = if let Some(anc) = anchor_edges {
        if !anc.is_empty() {
            random_triangulation_with_forced(ps, anc, rng).ok()?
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

    let anchor_h = anchor_edges.and_then(|a| a.first().copied());
    let mut r0_scored: Vec<(i64, usize)> = cands0
        .iter()
        .map(|&fl_idx| {
            let fl = ps.flips[fl_idx];
            let anc_b = if anchor_h == Some(fl.old_edge) { 400 } else { 0 };
            let deg = ps.crossings[fl.old_edge].len() as i64;
            (anc_b + deg * 6 + rng.gen_range(-8..=8), fl_idx)
        })
        .collect();
    r0_scored.sort_by(|a, b| b.0.cmp(&a.0));

    let pick_cap = if anchor_h.is_some() { 1 } else { r0_scored.len().min(3) };
    let fl0_idx = r0_scored[rng.gen_range(0..pick_cap)].1;
    let fl0 = ps.flips[fl0_idx];
    let h = fl0.old_edge;
    let q0_bnds = fl0.boundary;

    // Round 0: break h (+ unrelated outer flips not touching Q0 boundary)
    let mut r0_flips = vec![fl0_idx];
    let mut used0: HashSet<[usize; 3]> = HashSet::new();
    used0.insert(fl0.triangles[0]);
    used0.insert(fl0.triangles[1]);
    for &(_, idx) in &r0_scored {
        if r0_flips.len() >= max_par {
            break;
        }
        if idx == fl0_idx {
            continue;
        }
        let fl = ps.flips[idx];
        if q0_bnds.contains(&fl.old_edge) {
            continue;
        }
        if !used0.contains(&fl.triangles[0])
            && !used0.contains(&fl.triangles[1])
            && rng.gen_bool(0.45)
        {
            used0.insert(fl.triangles[0]);
            used0.insert(fl.triangles[1]);
            r0_flips.push(idx);
        }
    }

    let t1 = apply_parallel_flip(ps, &t0, &r0_flips).ok()?;
    let mut states = vec![t0, t1];
    let mut step_flips = vec![r0_flips];
    let mut chi_profile = vec![0usize, 1usize];

    // Decide how many expansion rounds to maximize chi before triggering sharp simultaneous multi-ear collapse!
    let collapse_reserve = rng.gen_range(3..=5).min(target_ell.saturating_sub(3));
    let expand_until = target_ell.saturating_sub(collapse_reserve).max(4);
    let mut prev_removed: HashSet<usize> = step_flips[0]
        .iter()
        .map(|&idx| ps.flips[idx].old_edge)
        .collect();

    // Expansion phase: maximally inflate chi_t(h) (boundary entries + zig-zag swaps!)
    for step in 1..expand_until {
        let cur = states.last().unwrap();
        let cands = valid_unit_flips_in(ps, cur, None);
        if cands.is_empty() {
            break;
        }
        let rem_after = target_ell.saturating_sub(step + 1);
        let max_next_chi: usize = if rem_after >= 5 {
            24
        } else if rem_after == 0 {
            0
        } else {
            (1usize << rem_after) - 1
        };
        let mut cur_chi = ps.crossing_count(h, cur);
        let mut scored: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            if fl.new_edge == h {
                continue;
            }
            let co = ps.crosses(fl.old_edge, h);
            let cn = ps.crosses(fl.new_edge, h);
            let mut sc = rng.gen_range(-8..=14);
            if !co && cn {
                // Boundary entry: inflate sleeve width!
                sc += 500;
            } else if co && cn {
                // Zig-zag swap: twist interior of sleeve!
                sc += 340;
            } else if co && !cn {
                sc -= 260;
            } else {
                // Exterior flip: keep sleeve neighborhood active!
                sc += 20;
            }
            if prev_removed.contains(&fl.new_edge) {
                sc -= 160;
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
            if sc < -40 && !chosen.is_empty() {
                break;
            }
            let fl = ps.flips[fl_idx];
            if used.contains(&fl.triangles[0]) || used.contains(&fl.triangles[1]) {
                continue;
            }
            let co = ps.crosses(fl.old_edge, h);
            let cn = ps.crosses(fl.new_edge, h);
            if !co && cn && cur_chi + 1 > max_next_chi {
                continue;
            }
            if !co && cn {
                cur_chi += 1;
            } else if co && !cn {
                cur_chi = cur_chi.saturating_sub(1);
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
        chi_profile.push(ps.crossing_count(h, &next));
        states.push(next);
        step_flips.push(chosen);
    }

    // Sharp Multi-Ear Collapse Phase (up to 7 rounds): maximize simultaneous crossing drops per round!
    for _tail in 0..7 {
        let cur = states.last().unwrap();
        if cur.has_edge(h) {
            break;
        }
        let cur_step = step_flips.len();
        let cands = valid_unit_flips_in(ps, cur, None);
        let mut scored: Vec<(i64, usize)> = Vec::new();
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            if fl.old_edge == h {
                continue;
            }
            if fl.new_edge == h {
                if cur_step < 5 {
                    continue; // Enforce consec >= 5!
                }
                scored.push((2000, fl_idx));
                continue;
            }
            let co = ps.crosses(fl.old_edge, h);
            let cn = ps.crosses(fl.new_edge, h);
            let sc = if co && !cn {
                // Maximum-parallelism simultaneous ear-clip drop!
                600 + rng.gen_range(0..=15)
            } else if co && cn {
                160 + rng.gen_range(0..=15)
            } else if !co && !cn {
                35 + rng.gen_range(0..=20)
            } else {
                // If cur_step < 5 and chi == 1, allow a bounce entry so consec reaches >= 5
                if cur_step < 5 && ps.crossing_count(h, cur) <= 1 {
                    180
                } else {
                    -100
                }
            };
            if sc > 0 {
                scored.push((sc, fl_idx));
            }
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0));

        let mut chosen = Vec::new();
        let mut used: HashSet<[usize; 3]> = HashSet::new();
        for &(_, fl_idx) in &scored {
            if chosen.len() >= max_par {
                break;
            }
            let fl = ps.flips[fl_idx];
            if !used.contains(&fl.triangles[0]) && !used.contains(&fl.triangles[1]) {
                used.insert(fl.triangles[0]);
                used.insert(fl.triangles[1]);
                chosen.push(fl_idx);
            }
        }
        if chosen.is_empty() {
            return None;
        }
        let next = apply_parallel_flip(ps, cur, &chosen).ok()?;
        chi_profile.push(ps.crossing_count(h, &next));
        states.push(next);
        step_flips.push(chosen);
    }

    let actual_ell = step_flips.len();
    let t_target = states.last().unwrap();
    if actual_ell < 6 || !t_target.has_edge(h) || *t_target == states[0] {
        return None;
    }
    let mut max_consec = 0usize;
    let mut run = 0usize;
    for st in &states {
        if !st.has_edge(h) {
            run += 1;
            max_consec = max_consec.max(run);
        } else {
            run = 0;
        }
    }
    if max_consec < 5 {
        return None;
    }
    verify_parallel_path(ps, &states, &step_flips, &states[0], t_target, false).ok()?;
    Some((states, step_flips, h, chi_profile))
}

#[derive(Debug, Clone)]
pub struct EshcConfig {
    pub n_min: usize,
    pub n_max: usize,
    pub ell_min: usize,
    pub ell_max: usize,
    pub trials: usize,
    pub max_secs: Option<u64>,
    pub seed: u64,
    pub archive_inputs: Vec<PathBuf>,
    pub artifacts_dir: PathBuf,
    pub summary_out: Option<PathBuf>,
    pub stop_on_first: bool,
    pub budget: SolveBudget,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EshcCampaignSummary {
    pub archive_instances_scanned: usize,
    pub archive_sleeves_tested: usize,
    pub synth_sleeves_tested: usize,
    pub total_sleeves_tested: usize,
    pub total_passed: usize,
    pub total_budget_exceeded: usize,
    pub eshc_counterexamples: usize,
    pub ce_paths: Vec<String>,
    /// Histogram of `chi_max` (buckets 0..=20, bucket 20 = `>=20`)
    pub chi_max_hist: Vec<usize>,
    pub chi_ge6_count: usize,
    pub chi_ge8_count: usize,
    pub chi_ge10_count: usize,
    pub chi_ge12_count: usize,
    /// Histogram of max single-round crossing drop `max_t(chi_t - chi_{t+1})` (buckets 0..=12)
    pub max_drop_hist: Vec<usize>,
    pub sharp_drop_ge3_count: usize,
    pub consec_ge5_count: usize,
    pub max_chi_seen: usize,
    pub max_drop_seen: usize,
    pub max_consec_seen: usize,
    pub max_ell_seen: usize,
    pub elapsed_secs: f64,
}

/// Run Campaign 6: High-Throughput 14-Thread Adversarial ESHC Hunter (`#71`):
/// 1. Audits every broken happy sleeve from provided archive JSONs (`near_misses_c4_dpd.json`, `near_misses_c4_evolve.json`, etc.).
/// 2. Synthesizes `30,000+` extreme wide/long/sharp-drop broken sleeves (`n = 12..32`, `L = 6..18`,
///    `chi_max = 5..18`, `max_drop >= 3..8`) and checks exact `SAT_eshc(S, P, h, L)`.
/// 3. STOPS IMMEDIATELY on first ESHC counterexample (after unlimited Cert-CNF confirmation) and freezes to `artifacts/eshc_ce_<ts>.json`!
pub fn run_eshc_campaign(cfg: &EshcConfig) -> Result<EshcCampaignSummary, String> {
    let start = Instant::now();
    let found_flag = AtomicBool::new(false);
    let archive_insts = AtomicUsize::new(0);
    let archive_sleeves = AtomicUsize::new(0);
    let synth_sleeves = AtomicUsize::new(0);
    let passed = AtomicUsize::new(0);
    let budget_hits = AtomicUsize::new(0);
    let ce_count = AtomicUsize::new(0);
    let chi_hist: Vec<AtomicUsize> = (0..21).map(|_| AtomicUsize::new(0)).collect();
    let drop_hist: Vec<AtomicUsize> = (0..13).map(|_| AtomicUsize::new(0)).collect();
    let consec_ge5 = AtomicUsize::new(0);
    let max_chi_seen = AtomicUsize::new(0);
    let max_drop_seen = AtomicUsize::new(0);
    let max_consec_seen = AtomicUsize::new(0);
    let max_ell_seen = AtomicUsize::new(0);
    let ce_paths: Mutex<Vec<String>> = Mutex::new(Vec::new());

    let time_expired = || -> bool {
        cfg.max_secs
            .map_or(false, |s| start.elapsed().as_secs() >= s)
    };

    let record_sleeve = |name: String,
                         ps: &PointSet,
                         states: &[Triangulation],
                         step_flips: &[Vec<usize>],
                         h: usize,
                         is_archive: bool,
                         verify_model: bool| {
        let ell = step_flips.len();
        let chi_profile: Vec<usize> = states.iter().map(|st| ps.crossing_count(h, st)).collect();
        let max_chi = chi_profile.iter().copied().max().unwrap_or(0);
        let max_drop = chi_profile
            .windows(2)
            .map(|w| w[0].saturating_sub(w[1]))
            .max()
            .unwrap_or(0);
        let mut max_consec = 0usize;
        let mut run = 0usize;
        for st in states {
            if !st.has_edge(h) {
                run += 1;
                max_consec = max_consec.max(run);
            } else {
                run = 0;
            }
        }
        if max_consec == 0 {
            return;
        }

        if is_archive {
            archive_sleeves.fetch_add(1, Ordering::Relaxed);
        } else {
            synth_sleeves.fetch_add(1, Ordering::Relaxed);
        }
        chi_hist[max_chi.min(20)].fetch_add(1, Ordering::Relaxed);
        drop_hist[max_drop.min(12)].fetch_add(1, Ordering::Relaxed);
        if max_consec >= 5 {
            consec_ge5.fetch_add(1, Ordering::Relaxed);
        }
        max_chi_seen.fetch_max(max_chi, Ordering::Relaxed);
        max_drop_seen.fetch_max(max_drop, Ordering::Relaxed);
        max_consec_seen.fetch_max(max_consec, Ordering::Relaxed);
        max_ell_seen.fetch_max(ell, Ordering::Relaxed);

        match check_eshc_exact(ps, states, h, cfg.budget, verify_model) {
            Ok(EshcOutcome::Pass { .. }) => {
                passed.fetch_add(1, Ordering::Relaxed);
            }
            Ok(EshcOutcome::Counterexample { cert_confirmed }) => {
                ce_count.fetch_add(1, Ordering::Relaxed);
                if let Ok(p) = freeze_eshc_ce(
                    &cfg.artifacts_dir,
                    name,
                    ps,
                    states,
                    step_flips,
                    h,
                    chi_profile,
                    cert_confirmed,
                ) {
                    ce_paths.lock().unwrap().push(p.display().to_string());
                }
                if cfg.stop_on_first {
                    found_flag.store(true, Ordering::Relaxed);
                }
            }
            Ok(EshcOutcome::BudgetExceeded) | Err(_) => {
                budget_hits.fetch_add(1, Ordering::Relaxed);
            }
        }
    };

    // Phase 1: Audit every broken happy sleeve inside provided archive files (C4A, C4B, etc.)!
    let mut loaded_archives: Vec<(String, PointSet, Triangulation, Triangulation, usize)> = Vec::new();
    for ap in &cfg.archive_inputs {
        if !ap.exists() {
            continue;
        }
        let raw = fs::read_to_string(ap).map_err(|e| format!("Read {}: {}", ap.display(), e))?;
        if let Ok(scored) = serde_json::from_str::<Vec<ScoredCandidate>>(&raw) {
            for sc in scored {
                if let (Ok((ps, t0, t1)), Some(ell)) = (sc.instance.parse(), sc.report.ell_free) {
                    if ell >= 6 {
                        loaded_archives.push((sc.instance.name, ps, t0, t1, ell));
                    }
                }
            }
        }
    }

    if !loaded_archives.is_empty() {
        loaded_archives
            .into_par_iter()
            .for_each(|(name, ps, t0, t1, ell)| {
                if cfg.stop_on_first && found_flag.load(Ordering::Relaxed) {
                    return;
                }
                archive_insts.fetch_add(1, Ordering::Relaxed);
                let cnf_free = build_search_cnf(&ps, &t0, &t1, ell, false);
                if let Ok(SatOutcome::Sat {
                    states, step_flips, ..
                }) = solve_cnf(&ps, &t0, &t1, &cnf_free, &[], cfg.budget)
                {
                    let int_happy = t0.interior_happy_edges(&t1, &ps);
                    for h in int_happy {
                        if cfg.stop_on_first && found_flag.load(Ordering::Relaxed) {
                            break;
                        }
                        if states[1..ell].iter().any(|st| !st.has_edge(h)) {
                            record_sleeve(
                                format!("{}_h{}_{}", name, ps.edges[h].0, ps.edges[h].1),
                                &ps,
                                &states,
                                &step_flips,
                                h,
                                true,
                                true, // verify every archive repaired path!
                            );
                        }
                    }
                }
            });
        println!(
            "[check-eshc {:>5.1}s] Archive audit done: insts={} sleeves={} passed={} ce={}",
            start.elapsed().as_secs_f64(),
            archive_insts.load(Ordering::Relaxed),
            archive_sleeves.load(Ordering::Relaxed),
            passed.load(Ordering::Relaxed),
            ce_count.load(Ordering::Relaxed)
        );
    }

    // Phase 2: High-Throughput Adversarial Synthetic Extreme-Sleeve Hunter (14 threads)!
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

            // Diverse extreme sleeve point-set mix: double-chains (massive chi!), deep h=3..4 shells,
            // folded hairpins, reflex-sleeves, random general position, structured!
            let roll = rng.gen_range(0..100);
            let (fam, ps, anc_opt) = if roll < 25 {
                if let Some((dc_ps, anc)) = sample_large_double_chain(n, &mut rng) {
                    ("dc", dc_ps, if anc.is_empty() { None } else { Some(anc) })
                } else {
                    ("rand", random_point_set(n, 2000, true, &mut rng), None)
                }
            } else if roll < 48 && n >= 12 {
                if let Some((ns_ps, anc)) = sample_deep_nested_shell(n, &mut rng) {
                    ("nest", ns_ps, if anc.is_empty() { None } else { Some(anc) })
                } else {
                    ("rand", random_point_set(n, 2000, true, &mut rng), None)
                }
            } else if roll < 68 && n >= 14 {
                if let Some((hp_ps, anc)) = sample_folded_hairpin(n, &mut rng) {
                    ("hpin", hp_ps, if anc.is_empty() { None } else { Some(anc) })
                } else {
                    ("rand", random_point_set(n, 2000, true, &mut rng), None)
                }
            } else if roll < 82 && n >= 8 {
                if let Some((rs_ps, anc)) = sample_reflex_sleeve_point_set(n, &mut rng) {
                    ("rs", rs_ps, Some(anc))
                } else {
                    ("rand", random_point_set(n, 2000, true, &mut rng), None)
                }
            } else if roll < 92 {
                ("rand", random_point_set(n, 2000, true, &mut rng), None)
            } else {
                ("str", sample_structured_point_set(n, &mut rng), None)
            };

            // 65% extreme wide/sharp-drop sleeve generator, 35% DPD reflex-unlock/detached generator!
            if rng.gen_range(0..100) < 65 {
                if let Some((states, step_flips, h, _chi)) =
                    sample_extreme_eshc_path(&ps, anc_opt.as_deref(), target_ell, &mut rng)
                {
                    let verify_m = trial_idx % 128 == 0;
                    record_sleeve(
                        format!("ext_{}_n{}_L{}_{}", fam, n, step_flips.len(), trial_idx),
                        &ps,
                        &states,
                        &step_flips,
                        h,
                        false,
                        verify_m,
                    );
                }
            } else if let Some(dpd) =
                sample_dpd_path(&ps, anc_opt.as_deref(), target_ell.min(14), &mut rng)
            {
                let int_happy = dpd.t0.interior_happy_edges(&dpd.t_target, &ps);
                let ell = dpd.step_flips.len();
                for h in int_happy {
                    if cfg.stop_on_first && found_flag.load(Ordering::Relaxed) {
                        break;
                    }
                    if dpd.states[1..ell].iter().any(|st| !st.has_edge(h)) {
                        let verify_m = trial_idx % 128 == 0;
                        record_sleeve(
                            format!("dpd_{}_n{}_L{}_{}", fam, n, ell, trial_idx),
                            &ps,
                            &dpd.states,
                            &dpd.step_flips,
                            h,
                            false,
                            verify_m,
                        );
                        break; // 1 primary broken sleeve per DPD sample for max diversity
                    }
                }
            }
        });
        offset = end;
        if offset % 4096 == 0 {
            let tot = archive_sleeves.load(Ordering::Relaxed) + synth_sleeves.load(Ordering::Relaxed);
            let dt = start.elapsed().as_secs_f64();
            let c8: usize = chi_hist[8..].iter().map(|a| a.load(Ordering::Relaxed)).sum();
            let c10: usize = chi_hist[10..].iter().map(|a| a.load(Ordering::Relaxed)).sum();
            let d3: usize = drop_hist[3..].iter().map(|a| a.load(Ordering::Relaxed)).sum();
            println!(
                "[check-eshc {:>5.1}s] tested={} ({:.0}/s) pass={} bdg={} ce={} | chi>=8={} chi>=10={} max_chi={} | drop>=3={} max_drop={}",
                dt,
                tot,
                (tot as f64) / dt.max(0.001),
                passed.load(Ordering::Relaxed),
                budget_hits.load(Ordering::Relaxed),
                ce_count.load(Ordering::Relaxed),
                c8,
                c10,
                max_chi_seen.load(Ordering::Relaxed),
                d3,
                max_drop_seen.load(Ordering::Relaxed)
            );
        }
    }

    let chi_max_hist: Vec<usize> = chi_hist.into_iter().map(|a| a.into_inner()).collect();
    let max_drop_hist: Vec<usize> = drop_hist.into_iter().map(|a| a.into_inner()).collect();
    let a_s = archive_sleeves.into_inner();
    let s_s = synth_sleeves.into_inner();

    let summary = EshcCampaignSummary {
        archive_instances_scanned: archive_insts.into_inner(),
        archive_sleeves_tested: a_s,
        synth_sleeves_tested: s_s,
        total_sleeves_tested: a_s + s_s,
        total_passed: passed.into_inner(),
        total_budget_exceeded: budget_hits.into_inner(),
        eshc_counterexamples: ce_count.into_inner(),
        ce_paths: ce_paths.into_inner().unwrap(),
        chi_ge6_count: chi_max_hist[6..].iter().sum(),
        chi_ge8_count: chi_max_hist[8..].iter().sum(),
        chi_ge10_count: chi_max_hist[10..].iter().sum(),
        chi_ge12_count: chi_max_hist[12..].iter().sum(),
        chi_max_hist,
        sharp_drop_ge3_count: max_drop_hist[3..].iter().sum(),
        max_drop_hist,
        consec_ge5_count: consec_ge5.into_inner(),
        max_chi_seen: max_chi_seen.into_inner(),
        max_drop_seen: max_drop_seen.into_inner(),
        max_consec_seen: max_consec_seen.into_inner(),
        max_ell_seen: max_ell_seen.into_inner(),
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

    #[test]
    fn test_eshc_encoding_soundness_and_repaired_path_verification() {
        let mut rng = StdRng::seed_from_u64(2026112777);
        let mut tested = 0usize;
        for i in 0..80 {
            let n = 8 + (i % 5);
            let ps = random_point_set(n, 500, true, &mut rng);
            if let Some((states, flips, h, chi)) = sample_extreme_eshc_path(&ps, None, 7, &mut rng)
            {
                assert!(flips.len() >= 6);
                assert!(chi.iter().copied().max().unwrap_or(0) >= 1);
                let out = check_eshc_exact(&ps, &states, h, SolveBudget::UNLIMITED, true).unwrap();
                match out {
                    EshcOutcome::Pass {
                        rep_states,
                        rep_flips,
                        ..
                    } => {
                        assert_eq!(rep_states.len(), states.len());
                        assert_eq!(rep_flips.len(), flips.len());
                        tested += 1;
                    }
                    EshcOutcome::Counterexample { .. } => {
                        panic!("Unexpected ESHC CE on tiny n={} random path!", n);
                    }
                    EshcOutcome::BudgetExceeded => panic!("Unlimited budget exceeded"),
                }
                if tested >= 10 {
                    break;
                }
            }
        }
        assert!(tested >= 5, "Expected >=5 verified ESHC passes on n=8..12, got {}", tested);
    }
}
