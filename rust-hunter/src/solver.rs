use crate::cnf::{build_cert_cnf, build_search_cnf, crossing_lower_bound, BuiltCnf, CnfKind};
use crate::geom::{orient2d, DirectedFlip, PointSet, Triangulation};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::ffi::{c_char, c_void, CStr};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

mod ffi {
    use std::ffi::{c_char, c_void};

    extern "C" {
        pub fn rh_cadical_new() -> *mut c_void;
        pub fn rh_cadical_free(ptr: *mut c_void);
        pub fn rh_cadical_add_clause(ptr: *mut c_void, lits: *const i32, len: usize);
        pub fn rh_cadical_assume(ptr: *mut c_void, lit: i32);
        pub fn rh_cadical_limit(ptr: *mut c_void, name: *const c_char, val: i64) -> i32;
        pub fn rh_cadical_set_terminate(
            ptr: *mut c_void,
            state: *mut c_void,
            cb: Option<extern "C" fn(*mut c_void) -> i32>,
        );
        pub fn rh_cadical_solve(ptr: *mut c_void) -> i32;
        pub fn rh_cadical_val(ptr: *mut c_void, lit: i32) -> i32;
        pub fn rh_cadical_failed(ptr: *mut c_void, lit: i32) -> i32;
        pub fn rh_cadical_stat(ptr: *mut c_void, name: *const c_char) -> i64;
        pub fn rh_cadical_version() -> *const c_char;
    }
}

struct DeadlineState {
    deadline: Instant,
    ticks: u32,
}

extern "C" fn deadline_terminate_cb(state: *mut c_void) -> i32 {
    if state.is_null() {
        return 0;
    }
    let st = unsafe { &mut *(state as *mut DeadlineState) };
    st.ticks = st.ticks.wrapping_add(1);
    if (st.ticks & 255) == 0 && Instant::now() >= st.deadline {
        1
    } else {
        0
    }
}

/// Safe RAII wrapper around in-process CaDiCaL 3.1.0 C++ solver.
pub struct InProcessCadical {
    handle: *mut c_void,
    deadline_state: Option<Box<DeadlineState>>,
}

impl InProcessCadical {
    pub fn new() -> Self {
        let handle = unsafe { ffi::rh_cadical_new() };
        assert!(!handle.is_null(), "Failed to allocate CaDiCaL solver");
        Self {
            handle,
            deadline_state: None,
        }
    }

    pub fn version() -> &'static str {
        unsafe {
            CStr::from_ptr(ffi::rh_cadical_version())
                .to_str()
                .unwrap_or("unknown")
        }
    }

    #[inline]
    pub fn add_clause(&mut self, lits: &[i32]) {
        unsafe {
            ffi::rh_cadical_add_clause(self.handle, lits.as_ptr(), lits.len());
        }
    }

    #[inline]
    pub fn assume(&mut self, lit: i32) {
        debug_assert_ne!(lit, 0);
        unsafe {
            ffi::rh_cadical_assume(self.handle, lit);
        }
    }

    pub fn limit_conflicts(&mut self, limit: i64) {
        unsafe {
            ffi::rh_cadical_limit(self.handle, c"conflicts".as_ptr() as *const c_char, limit);
        }
    }

    pub fn set_deadline(&mut self, deadline: Instant) {
        let mut boxed = Box::new(DeadlineState { deadline, ticks: 0 });
        let ptr: *mut c_void = (&mut *boxed as *mut DeadlineState).cast();
        unsafe {
            ffi::rh_cadical_set_terminate(self.handle, ptr, Some(deadline_terminate_cb));
        }
        self.deadline_state = Some(boxed);
    }

    pub fn solve(&mut self) -> i32 {
        unsafe { ffi::rh_cadical_solve(self.handle) }
    }

    pub fn solve_with_assumps(&mut self, assumps: &[i32]) -> i32 {
        for &a in assumps {
            self.assume(a);
        }
        self.solve()
    }

    #[inline]
    pub fn val_true(&self, var: i32) -> bool {
        debug_assert!(var > 0);
        unsafe { ffi::rh_cadical_val(self.handle, var) > 0 }
    }

    #[inline]
    pub fn failed(&self, lit: i32) -> bool {
        debug_assert_ne!(lit, 0);
        unsafe { ffi::rh_cadical_failed(self.handle, lit) != 0 }
    }

    pub fn stat(&self, name: &CStr) -> usize {
        let v = unsafe { ffi::rh_cadical_stat(self.handle, name.as_ptr()) };
        if v < 0 { 0 } else { v as usize }
    }
}

impl Default for InProcessCadical {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for InProcessCadical {
    fn drop(&mut self) {
        unsafe {
            ffi::rh_cadical_set_terminate(self.handle, std::ptr::null_mut(), None);
            ffi::rh_cadical_free(self.handle);
        }
        // deadline_state drops safely after terminator is disconnected & solver freed
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SolveBudget {
    pub conflict_limit: Option<u32>,
    pub time_limit_ms: Option<u64>,
}

impl SolveBudget {
    pub const UNLIMITED: Self = Self {
        conflict_limit: None,
        time_limit_ms: None,
    };

    pub const fn search_default() -> Self {
        Self {
            conflict_limit: Some(50_000),
            time_limit_ms: Some(2_000),
        }
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SolveStatsReport {
    pub conflicts: usize,
    pub decisions: usize,
    pub propagations: usize,
    pub time_ms: f64,
    pub num_vars: usize,
    pub num_clauses: usize,
}

#[derive(Debug, Clone)]
pub enum SatOutcome {
    Sat {
        states: Vec<Triangulation>,
        step_flips: Vec<Vec<usize>>,
        stats: SolveStatsReport,
    },
    Unsat {
        stats: SolveStatsReport,
    },
    BudgetExceeded {
        stats: SolveStatsReport,
    },
}

/// Solve a `BuiltCnf` (plus optional extra clauses) using in-process CaDiCaL 3.1.0,
/// enforcing optional conflict and wall-clock time budgets.
pub fn solve_cnf(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    cnf: &BuiltCnf,
    extra_clauses: &[Vec<i32>],
    budget: SolveBudget,
) -> Result<SatOutcome, String> {
    let start = Instant::now();
    let total_clauses = cnf.clauses.len() + extra_clauses.len();

    if cnf.has_empty_clause() || extra_clauses.iter().any(|c| c.is_empty()) {
        return Ok(SatOutcome::Unsat {
            stats: SolveStatsReport {
                conflicts: 0,
                decisions: 0,
                propagations: 0,
                time_ms: start.elapsed().as_secs_f64() * 1000.0,
                num_vars: cnf.num_vars,
                num_clauses: total_clauses,
            },
        });
    }

    let mut solver = InProcessCadical::new();
    if let Some(lim) = budget.conflict_limit {
        solver.limit_conflicts(lim as i64);
    }
    if let Some(ms) = budget.time_limit_ms {
        solver.set_deadline(start + Duration::from_millis(ms));
    }

    for cl in &cnf.clauses {
        solver.add_clause(cl);
    }
    for cl in extra_clauses {
        solver.add_clause(cl);
    }

    let code = solver.solve();
    let stats = SolveStatsReport {
        conflicts: solver.stat(c"conflicts"),
        decisions: solver.stat(c"decisions"),
        propagations: solver.stat(c"propagations"),
        time_ms: start.elapsed().as_secs_f64() * 1000.0,
        num_vars: cnf.num_vars,
        num_clauses: total_clauses,
    };

    match code {
        10 => {
            let (states, step_flips) =
                cnf.extract_and_verify_path(ps, t0, t_target, |v| solver.val_true(v))?;
            Ok(SatOutcome::Sat {
                states,
                step_flips,
                stats,
            })
        }
        20 => Ok(SatOutcome::Unsat { stats }),
        0 => Ok(SatOutcome::BudgetExceeded { stats }),
        other => Err(format!("Unexpected CaDiCaL return code: {}", other)),
    }
}

/// Compute exact parallel flip distance (`lock_happy = false` for `d_p^free`,
/// `lock_happy = true` for `d_p^happy`) via iterative deepening SAT using either Search or Cert CNF.
pub fn exact_sat_distance(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    lock_happy: bool,
    kind: CnfKind,
    max_ell: usize,
    budget: SolveBudget,
) -> Result<Option<(usize, Vec<Triangulation>, Vec<Vec<usize>>, SolveStatsReport)>, String> {
    if t0 == t_target {
        return Ok(Some((
            0,
            vec![t0.clone()],
            vec![],
            SolveStatsReport::default(),
        )));
    }
    let start_ell = crossing_lower_bound(ps, t0, t_target).max(1);
    for ell in start_ell..=max_ell {
        let cnf = match kind {
            CnfKind::Search => build_search_cnf(ps, t0, t_target, ell, lock_happy),
            CnfKind::Cert => build_cert_cnf(ps, t0, t_target, ell, lock_happy),
        };
        match solve_cnf(ps, t0, t_target, &cnf, &[], budget)? {
            SatOutcome::Sat {
                states,
                step_flips,
                stats,
            } => return Ok(Some((ell, states, step_flips, stats))),
            SatOutcome::Unsat { .. } => continue,
            SatOutcome::BudgetExceeded { .. } => return Ok(None),
        }
    }
    Ok(None)
}

/// Count how many distinct interior happy edges are broken at least once along `states`.
pub fn count_broken_interior_happy(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    states: &[Triangulation],
) -> usize {
    let int_happy = t0.interior_happy_edges(t_target, ps);
    int_happy
        .iter()
        .filter(|&&h| states.iter().any(|st| !st.has_edge(h)))
        .count()
}

/// Compute the maximum number of CONSECUTIVE intermediate states in which any single
/// interior happy edge is absent along `states`.
/// By Theorem B (`artifacts/theory_notes.md`), any essential broken happy edge in a minimal
/// counterexample MUST have `max_consecutive_broken >= 4` (which requires `ell* >= 5`).
pub fn max_consecutive_broken_happy(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    states: &[Triangulation],
) -> usize {
    let int_happy = t0.interior_happy_edges(t_target, ps);
    let mut best = 0usize;
    for &h in &int_happy {
        let mut run = 0usize;
        for st in states {
            if !st.has_edge(h) {
                run += 1;
                if run > best {
                    best = run;
                }
            } else {
                run = 0;
            }
        }
    }
    best
}

/// Build auxiliary CNF clauses forcing at least one interior happy edge `h` to remain absent
/// for at least `min_consec` consecutive intermediate states (`1..ell`).
fn build_long_happy_break_clauses(
    cnf_free: &BuiltCnf,
    int_happy: &[usize],
    min_consec: usize,
) -> Vec<Vec<i32>> {
    let ell = cnf_free.ell;
    if ell <= min_consec || int_happy.is_empty() || min_consec == 0 {
        return vec![];
    }
    if min_consec == 1 {
        let mut cl = Vec::new();
        for &h in int_happy {
            for i in 1..ell {
                if let Some(vh) = cnf_free.edge_vars[i][h] {
                    cl.push(-vh);
                }
            }
        }
        return if cl.is_empty() { vec![] } else { vec![cl] };
    }

    let mut extra = Vec::new();
    let mut selectors = Vec::new();
    let mut next_aux = (cnf_free.num_vars as i32) + 1;

    // Window [s .. s + min_consec) inside 1..ell => s in 1 ..= (ell - min_consec)
    for &h in int_happy {
        for s in 1..=(ell - min_consec) {
            let mut lits = Vec::with_capacity(min_consec);
            let mut ok = true;
            for step in s..(s + min_consec) {
                if let Some(vh) = cnf_free.edge_vars[step][h] {
                    lits.push(-vh);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                let z = next_aux;
                next_aux += 1;
                selectors.push(z);
                for lit in lits {
                    extra.push(vec![-z, lit]);
                }
            }
        }
    }
    if selectors.is_empty() {
        return vec![];
    }
    extra.push(selectors);
    extra
}

/// Extract a `(P_free_flips, P_happy_flips)` pair at depth `ell_star` for Surgical Quad-Blocking:
/// - `P_free_flips`: an optimal length-`ell_star` path breaking an interior happy edge for
///   `>= min_consec` (default 4) consecutive intermediate states (falling back to `>= 1` if needed).
/// - `P_happy_flips`: a happy-preserving length-`ell_star` path.
pub fn extract_quad_block_pair(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell_star: usize,
    min_consec: usize,
    budget: SolveBudget,
) -> Option<(Vec<Vec<usize>>, Vec<Vec<usize>>)> {
    let int_happy = t0.interior_happy_edges(t_target, ps);
    if int_happy.is_empty() || ell_star <= min_consec {
        return None;
    }

    let cnf_free = build_search_cnf(ps, t0, t_target, ell_star, false);
    let extra = build_long_happy_break_clauses(&cnf_free, &int_happy, min_consec);
    if extra.is_empty() {
        return None;
    }
    let free_flips = match solve_cnf(ps, t0, t_target, &cnf_free, &extra, budget).ok()? {
        SatOutcome::Sat { step_flips, .. } => step_flips,
        _ => return None,
    };

    let cnf_happy = build_search_cnf(ps, t0, t_target, ell_star, true);
    let happy_flips = match solve_cnf(ps, t0, t_target, &cnf_happy, &[], budget).ok()? {
        SatOutcome::Sat { step_flips, .. } => step_flips,
        _ => return None,
    };

    Some((free_flips, happy_flips))
}

#[inline]
pub fn canonical_undirected_quad(fl: &DirectedFlip) -> [usize; 4] {
    let mut q = [fl.old_u, fl.old_v, fl.new_u, fl.new_v];
    q.sort_unstable();
    q
}

/// Result of extracting an UNSAT-core backbone quad hitlist `Core ⊆ U = AllQuads(S) \ Quads(P_free)`
/// for `SAT_happy(L)`.
///
/// Mathematical guarantee when `CoreHitlist::Core { core_flips, .. }` is returned:
/// - `P_free` uses ZERO quads in `Core`, while
/// - EVERY valid happy-preserving parallel flip path of length `<= L` MUST use AT LEAST ONE quad in `Core`!
/// - If `core_flips.is_empty()` (`|Core| == 0`), `SAT_happy(L)` is already UNSAT (counterexample!).
#[derive(Debug, Clone)]
pub enum CoreHitlist {
    /// `SAT_happy(L)` succeeds using ONLY quads already used by `P_free` (no external core).
    NoCore,
    /// `SAT_happy(L) ∧ ⋀_{Q ∈ Core} ¬used(Q)` is UNSAT!
    Core {
        /// Representative directed flip for each undirected quad in the shrunk UNSAT core.
        core_flips: Vec<DirectedFlip>,
        /// Sorted 4-vertex sets of each undirected quad in the shrunk UNSAT core.
        core_quads: Vec<[usize; 4]>,
        /// Raw UNSAT core size returned by CaDiCaL `failed()` before shrinking.
        raw_core_size: usize,
    },
    BudgetExceeded,
}

/// Compute the UNSAT-core backbone quad hitlist `Core ⊆ AllQuads(S) \ Quads(P_free)` for `SAT_happy(ell)`
/// using one incremental CaDiCaL 3.1.0 instance with assumption literals `¬used(Q)` and `failed()`.
/// Performs 1-pass greedy core shrinking when `1 < raw_core.len() <= 16`.
pub fn compute_unsat_core_hitlist(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell: usize,
    free_step_flips: &[Vec<usize>],
    budget: SolveBudget,
) -> CoreHitlist {
    let start = Instant::now();
    let mut q_free: HashSet<[usize; 4]> = HashSet::new();
    for step in free_step_flips {
        for &fl_idx in step {
            q_free.insert(canonical_undirected_quad(&ps.flips[fl_idx]));
        }
    }

    let cnf_happy = build_search_cnf(ps, t0, t_target, ell, true);
    if cnf_happy.has_empty_clause() {
        return CoreHitlist::Core {
            core_flips: vec![],
            core_quads: vec![],
            raw_core_size: 0,
        };
    }

    // Group all undirected quads NOT in q_free that appear alive in cnf_happy
    let mut quad_map: HashMap<[usize; 4], (DirectedFlip, Vec<i32>)> = HashMap::new();
    for i in 0..ell {
        for (fl_idx, fl) in ps.flips.iter().enumerate() {
            let Some(vf) = cnf_happy.flip_vars[i][fl_idx] else {
                continue;
            };
            let q = canonical_undirected_quad(fl);
            if q_free.contains(&q) {
                continue;
            }
            quad_map
                .entry(q)
                .or_insert_with(|| (*fl, Vec::new()))
                .1
                .push(vf);
        }
    }

    // Deterministic order of candidate U quads
    let mut u_quads: Vec<([usize; 4], DirectedFlip, Vec<i32>)> = quad_map
        .into_iter()
        .map(|(q, (fl, vfs))| (q, fl, vfs))
        .collect();
    u_quads.sort_by_key(|x| x.0);

    let mut solver = InProcessCadical::new();
    if let Some(lim) = budget.conflict_limit {
        solver.limit_conflicts(lim as i64);
    }
    if let Some(ms) = budget.time_limit_ms {
        solver.set_deadline(start + Duration::from_millis(ms));
    }

    for cl in &cnf_happy.clauses {
        solver.add_clause(cl);
    }

    // Add indicator var `used(Q)` for each Q in U: `f(fl, i) => used(Q)` i.e. `[-vf, +u_var]`
    let mut next_var = (cnf_happy.num_vars as i32) + 1;
    let mut u_vars: Vec<i32> = Vec::with_capacity(u_quads.len());
    for (_, _, vfs) in &u_quads {
        let u_var = next_var;
        next_var += 1;
        u_vars.push(u_var);
        for &vf in vfs {
            solver.add_clause(&[-vf, u_var]);
        }
    }

    let assumps: Vec<i32> = u_vars.iter().map(|&v| -v).collect();
    let code = solver.solve_with_assumps(&assumps);
    match code {
        10 => CoreHitlist::NoCore,
        0 => CoreHitlist::BudgetExceeded,
        20 => {
            let mut active_indices: Vec<usize> = (0..u_quads.len())
                .filter(|&idx| solver.failed(-u_vars[idx]))
                .collect();
            let raw_core_size = active_indices.len();

            // 1-pass greedy shrink if 1 < |Core| <= 16 (reusing same incremental solver & learnt clauses!)
            if active_indices.len() > 1 && active_indices.len() <= 16 {
                let candidates = active_indices.clone();
                let mut cur_set: Vec<usize> = active_indices;
                for &drop_idx in &candidates {
                    if !cur_set.contains(&drop_idx) || cur_set.len() <= 1 {
                        continue;
                    }
                    let trial: Vec<i32> = cur_set
                        .iter()
                        .copied()
                        .filter(|&x| x != drop_idx)
                        .map(|x| -u_vars[x])
                        .collect();
                    // Reset per-call conflict limit for fast incremental re-check
                    if let Some(lim) = budget.conflict_limit {
                        solver.limit_conflicts((lim.min(10_000)) as i64);
                    }
                    let rc = solver.solve_with_assumps(&trial);
                    if rc == 20 {
                        // Still UNSAT without drop_idx! Also intersect with solver.failed() to drop even more!
                        cur_set.retain(|&x| x != drop_idx && solver.failed(-u_vars[x]));
                    } else if rc == 0 {
                        // Budget hit during shrink; stop shrinking and return best valid core so far
                        break;
                    }
                }
                active_indices = cur_set;
            }

            let core_quads = active_indices.iter().map(|&i| u_quads[i].0).collect();
            let core_flips = active_indices.iter().map(|&i| u_quads[i].1).collect();
            CoreHitlist::Core {
                core_flips,
                core_quads,
                raw_core_size,
            }
        }
        _ => CoreHitlist::BudgetExceeded,
    }
}

/// Result of exact incremental Critical Gap Quad analysis (`crit_all`, `crit_nontriv`, `crit_unentailed`).
#[derive(Debug, Clone, Default)]
pub struct CriticalGapReport {
    /// Total happy backbone quads (forced in EVERY happy-preserving path of length `<= ell`).
    pub happy_backbone_count: usize,
    /// Happy backbone quads avoidable in `SAT_free(ell)`.
    pub crit_all_flips: Vec<DirectedFlip>,
    /// Non-trivial critical gap quads (`not (old in T0 && new in T1)` in either direction):
    /// forced in EVERY `SAT_happy(ell)` path yet avoidable in `SAT_free(ell)`.
    pub crit_nontriv_flips: Vec<DirectedFlip>,
    /// Non-trivial critical gap quads that are genuinely deformable (#31): at least 1 of Q's 4 CCW turns
    /// is NEITHER directly required by `req(P_free)` NOR 5-point Grassmann–Plücker entailed by `req(P_free)`!
    pub crit_unentailed_flips: Vec<DirectedFlip>,
    /// For the first unentailed (or non-trivial) critical gap quad, an optimal `P_free` avoiding it.
    pub avoiding_free_flips: Option<Vec<Vec<usize>>>,
}

#[inline]
fn is_direct_t0_t1_quad(fl: &DirectedFlip, t0: &Triangulation, t_target: &Triangulation) -> bool {
    (t0.has_edge(fl.old_edge) && t_target.has_edge(fl.new_edge))
        || (t0.has_edge(fl.new_edge) && t_target.has_edge(fl.old_edge))
}

/// Exact CCW cyclic vertex order `(a, b, c, d)` of an empty convex quad flip `fl`.
fn quad_ccw_order(ps: &PointSet, fl: &DirectedFlip) -> [usize; 4] {
    let o = orient2d(
        ps.points[fl.old_u],
        ps.points[fl.old_v],
        ps.points[fl.new_u],
    );
    if o < 0 {
        [fl.old_u, fl.new_u, fl.old_v, fl.new_v]
    } else {
        [fl.old_u, fl.new_v, fl.old_v, fl.new_u]
    }
}

/// Build the `n x n x n` required-orientation sign table `req(P_free)` (`+1` forced CCW, `-1` forced CW, `0` free)
/// collecting every CCW triangle of `T0`, `T_target`, and all 4 CCW turns of every quad used in `P_free`.
fn build_req_sign_table(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    free_step_flips: &[Vec<usize>],
) -> Vec<i8> {
    let n = ps.n;
    let mut tab = vec![0i8; n * n * n];
    let set_pos = |tab: &mut [i8], a: usize, b: usize, c: usize| {
        if a == b || b == c || a == c {
            return;
        }
        let (x, y, z) = if orient2d(ps.points[a], ps.points[b], ps.points[c]) > 0 {
            (a, b, c)
        } else {
            (a, c, b)
        };
        tab[(x * n + y) * n + z] = 1;
        tab[(y * n + z) * n + x] = 1;
        tab[(z * n + x) * n + y] = 1;
        tab[(x * n + z) * n + y] = -1;
        tab[(z * n + y) * n + x] = -1;
        tab[(y * n + x) * n + z] = -1;
    };

    for &[a, b, c] in &ps.extract_triangles(t0) {
        set_pos(&mut tab, a, b, c);
    }
    for &[a, b, c] in &ps.extract_triangles(t_target) {
        set_pos(&mut tab, a, b, c);
    }
    for step in free_step_flips {
        for &fl_idx in step {
            let [a, b, c, d] = quad_ccw_order(ps, &ps.flips[fl_idx]);
            set_pos(&mut tab, a, b, c);
            set_pos(&mut tab, b, c, d);
            set_pos(&mut tab, c, d, a);
            set_pos(&mut tab, d, a, b);
        }
    }
    tab
}

/// Check if CCW turn `(a, b, c)` is directly in `req` OR 5-point Grassmann–Plücker entailed by `req`:
/// `orient(piv, p1, p2) * orient(piv, d, e) = orient(piv, p1, d)*orient(piv, p2, e) - orient(piv, p1, e)*orient(piv, p2, d)`.
fn is_ccw_turn_gp_entailed(n: usize, tab: &[i8], a: usize, b: usize, c: usize) -> bool {
    let get = |x: usize, y: usize, z: usize| -> i8 { tab[(x * n + y) * n + z] };
    if get(a, b, c) == 1 {
        return true;
    }
    let cyc = [(a, b, c), (b, c, a), (c, a, b)];
    for &(piv, p1, p2) in &cyc {
        for d in 0..n {
            if d == piv || d == p1 || d == p2 {
                continue;
            }
            let s_p1d = get(piv, p1, d);
            let s_p2d = get(piv, p2, d);
            if s_p1d == 0 && s_p2d == 0 {
                continue;
            }
            for e in (d + 1)..n {
                if e == piv || e == p1 || e == p2 {
                    continue;
                }
                let s_de = get(piv, d, e);
                if s_de == 0 {
                    continue;
                }
                let t1 = s_p1d * get(piv, p2, e);
                let t2 = get(piv, p1, e) * s_p2d;
                if t1 == s_de && t2 == -s_de {
                    return true;
                }
            }
        }
    }
    false
}

/// Returns true iff quad `fl` has at least one CCW turn NOT directly in `req(P_free)` and NOT
/// 5-point Grassmann–Plücker entailed by `req(P_free)` (#31).
pub fn is_quad_gp_unentailed(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    fl: &DirectedFlip,
    free_step_flips: &[Vec<usize>],
) -> bool {
    let tab = build_req_sign_table(ps, t0, t_target, free_step_flips);
    let [a, b, c, d] = quad_ccw_order(ps, fl);
    let turns = [(a, b, c), (b, c, d), (c, d, a), (d, a, b)];
    turns
        .iter()
        .any(|&(x, y, z)| !is_ccw_turn_gp_entailed(ps.n, &tab, x, y, z))
}

/// Fast incremental backbone-filtering computation of Critical Gap Quads (`crit_all`, `crit_nontriv`):
/// 1. Only quads appearing in a witness `happy_step_flips` can possibly be forced in EVERY `SAT_happy(ell)` path.
/// 2. In one incremental CaDiCaL solver for `SAT_happy(ell)`, test `¬used(Q)` for remaining candidate quads,
///    pruning ALL quads absent from each new SAT model in O(1) per call!
/// 3. For each surviving happy-backbone quad `Q`, test `SAT_free(ell) ∧ ¬used(Q)` in one incremental solver.
///    If SAT, `Q` is a critical gap quad (guaranteed `|Core| == 1` with `Core = {Q}`!).
pub fn compute_critical_gap_quads(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell: usize,
    happy_step_flips: &[Vec<usize>],
    budget: SolveBudget,
) -> CriticalGapReport {
    let start = Instant::now();
    let mut out = CriticalGapReport::default();

    // Candidate quads: only undirected quads actually used in `happy_step_flips`
    let mut cand_set: HashSet<[usize; 4]> = HashSet::new();
    let mut cand_quads: Vec<([usize; 4], DirectedFlip)> = Vec::new();
    for step in happy_step_flips {
        for &fl_idx in step {
            let fl = ps.flips[fl_idx];
            let q = canonical_undirected_quad(&fl);
            if cand_set.insert(q) {
                cand_quads.push((q, fl));
            }
        }
    }
    if cand_quads.is_empty() {
        return out;
    }
    cand_quads.sort_by_key(|x| x.0);

    let cnf_happy = build_search_cnf(ps, t0, t_target, ell, true);
    if cnf_happy.has_empty_clause() {
        return out;
    }

    // Build indicator vars `used_h(Q)` only for cand_quads
    let mut quad_to_cid: HashMap<[usize; 4], usize> = HashMap::with_capacity(cand_quads.len());
    for (ci, &(q, _)) in cand_quads.iter().enumerate() {
        quad_to_cid.insert(q, ci);
    }

    let mut solver_h = InProcessCadical::new();
    if let Some(ms) = budget.time_limit_ms {
        solver_h.set_deadline(start + Duration::from_millis(ms));
    }
    for cl in &cnf_happy.clauses {
        solver_h.add_clause(cl);
    }

    let mut next_var = (cnf_happy.num_vars as i32) + 1;
    let mut h_vars: Vec<i32> = Vec::with_capacity(cand_quads.len());
    for _ in 0..cand_quads.len() {
        h_vars.push(next_var);
        next_var += 1;
    }
    let mut cand_vfs: Vec<Vec<i32>> = vec![Vec::new(); cand_quads.len()];
    for i in 0..ell {
        for (fl_idx, fl) in ps.flips.iter().enumerate() {
            let Some(vf) = cnf_happy.flip_vars[i][fl_idx] else {
                continue;
            };
            if let Some(&cid) = quad_to_cid.get(&canonical_undirected_quad(fl)) {
                solver_h.add_clause(&[-vf, h_vars[cid]]);
                cand_vfs[cid].push(vf);
            }
        }
    }

    // Backbone filtering loop: any quad NOT used in an alternative SAT model is pruned immediately!
    let mut eliminated = vec![false; cand_quads.len()];
    let mut happy_backbone: Vec<([usize; 4], DirectedFlip)> = Vec::new();
    let per_call_conflicts = budget.conflict_limit.unwrap_or(50_000).min(8_000) as i64;

    for ci in 0..cand_quads.len() {
        if eliminated[ci] {
            continue;
        }
        solver_h.limit_conflicts(per_call_conflicts);
        let code = solver_h.solve_with_assumps(&[-h_vars[ci]]);
        match code {
            20 => {
                // Forced in EVERY SAT_happy(ell) path!
                happy_backbone.push(cand_quads[ci]);
            }
            10 => {
                // Avoidable! Prune ALL remaining candidates not used in this SAT model!
                eliminated[ci] = true;
                for cj in (ci + 1)..cand_quads.len() {
                    if !eliminated[cj] {
                        let used_in_model = cand_vfs[cj].iter().any(|&vf| solver_h.val_true(vf));
                        if !used_in_model {
                            eliminated[cj] = true;
                        }
                    }
                }
            }
            _ => break, // budget hit
        }
    }

    out.happy_backbone_count = happy_backbone.len();
    if happy_backbone.is_empty() {
        return out;
    }

    // Step 2: Check which happy backbone quads are AVOIDABLE in SAT_free(ell)
    let cnf_free = build_search_cnf(ps, t0, t_target, ell, false);
    if cnf_free.has_empty_clause() {
        return out;
    }
    let mut bb_to_idx: HashMap<[usize; 4], usize> = HashMap::with_capacity(happy_backbone.len());
    for (bi, &(q, _)) in happy_backbone.iter().enumerate() {
        bb_to_idx.insert(q, bi);
    }

    let mut solver_f = InProcessCadical::new();
    if let Some(ms) = budget.time_limit_ms {
        solver_f.set_deadline(start + Duration::from_millis(ms));
    }
    for cl in &cnf_free.clauses {
        solver_f.add_clause(cl);
    }
    let mut f_next = (cnf_free.num_vars as i32) + 1;
    let mut f_vars: Vec<i32> = Vec::with_capacity(happy_backbone.len());
    for _ in 0..happy_backbone.len() {
        f_vars.push(f_next);
        f_next += 1;
    }
    let mut f_vfs: Vec<Vec<i32>> = vec![Vec::new(); happy_backbone.len()];
    for i in 0..ell {
        for (fl_idx, fl) in ps.flips.iter().enumerate() {
            let Some(vf) = cnf_free.flip_vars[i][fl_idx] else {
                continue;
            };
            if let Some(&bi) = bb_to_idx.get(&canonical_undirected_quad(fl)) {
                solver_f.add_clause(&[-vf, f_vars[bi]]);
                f_vfs[bi].push(vf);
            }
        }
    }

    let mut known_avoidable = vec![false; happy_backbone.len()];
    let mut avoiding_paths: Vec<Option<Vec<Vec<usize>>>> = vec![None; happy_backbone.len()];
    for bi in 0..happy_backbone.len() {
        let (_, fl) = happy_backbone[bi];
        let is_nontriv = !is_direct_t0_t1_quad(&fl, t0, t_target);
        if known_avoidable[bi] {
            out.crit_all_flips.push(fl);
            if is_nontriv {
                out.crit_nontriv_flips.push(fl);
                if let Some(ref pf) = avoiding_paths[bi] {
                    if is_quad_gp_unentailed(ps, t0, t_target, &fl, pf) {
                        out.crit_unentailed_flips.push(fl);
                        out.avoiding_free_flips = Some(pf.clone());
                    } else if out.avoiding_free_flips.is_none() {
                        out.avoiding_free_flips = Some(pf.clone());
                    }
                }
            }
            continue;
        }
        solver_f.limit_conflicts(per_call_conflicts);
        let code = solver_f.solve_with_assumps(&[-f_vars[bi]]);
        if code == 10 {
            let model_path = cnf_free
                .extract_and_verify_path(ps, t0, t_target, |v| solver_f.val_true(v))
                .ok()
                .map(|(_, sf)| sf);
            out.crit_all_flips.push(fl);
            if is_nontriv {
                out.crit_nontriv_flips.push(fl);
                if let Some(ref pf) = model_path {
                    if is_quad_gp_unentailed(ps, t0, t_target, &fl, pf) {
                        out.crit_unentailed_flips.push(fl);
                        out.avoiding_free_flips = Some(pf.clone());
                    } else if out.avoiding_free_flips.is_none() {
                        out.avoiding_free_flips = Some(pf.clone());
                    }
                }
            }
            // Mark any other backbone quad not used in this SAT_free model as avoidable too!
            for bj in (bi + 1)..happy_backbone.len() {
                if !known_avoidable[bj] {
                    let used = f_vfs[bj].iter().any(|&vf| solver_f.val_true(vf));
                    if !used {
                        known_avoidable[bj] = true;
                        if avoiding_paths[bj].is_none() {
                            avoiding_paths[bj] = model_path.clone();
                        }
                    }
                }
            }
        } else if code == 0 {
            break;
        }
    }

    out
}

/// Extract a `(P_free_flips, Target_Core_flips)` pair for Targeted Core/Critical-Quad Destruction.
/// 1. First checks Critical Gap Quads (`crit_nontriv`): if any exist, returns `(avoiding_P_free, crit_nontriv_flips)`!
/// 2. Otherwise extracts a long happy-breaking `P_free` (>= 4 consec rounds, fallback >= 1) and computes
///    its minimal UNSAT backbone hitlist `Core ⊆ AllQuads \ Quads(P_free)`.
pub fn extract_core_destroy_target(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell_star: usize,
    budget: SolveBudget,
) -> Option<(Vec<Vec<usize>>, Vec<DirectedFlip>)> {
    let int_happy = t0.interior_happy_edges(t_target, ps);
    if int_happy.is_empty() || ell_star < 2 {
        return None;
    }

    // Priority 1: Non-trivial critical gap quads (exact |Core| == 1 targets!)
    let cnf_happy = build_search_cnf(ps, t0, t_target, ell_star, true);
    if let Ok(SatOutcome::Sat {
        step_flips: happy_flips,
        ..
    }) = solve_cnf(ps, t0, t_target, &cnf_happy, &[], budget)
    {
        let cg = compute_critical_gap_quads(ps, t0, t_target, ell_star, &happy_flips, budget);
        if !cg.crit_unentailed_flips.is_empty() {
            if let Some(p_free) = cg.avoiding_free_flips {
                return Some((p_free, cg.crit_unentailed_flips));
            }
        }
        if !cg.crit_nontriv_flips.is_empty() {
            if let Some(p_free) = cg.avoiding_free_flips {
                return Some((p_free, cg.crit_nontriv_flips));
            }
        }
    }

    // Priority 2: General UNSAT-core hitlist Core ⊆ AllQuads \ Quads(P_free)
    // Per Theorem C (#41), essential broken happy edges require >= 5 consecutive absent states!
    let cnf_free = build_search_cnf(ps, t0, t_target, ell_star, false);
    let mut best_free_flips: Option<Vec<Vec<usize>>> = None;
    for min_consec in [5usize, 4usize, 1usize] {
        if ell_star <= min_consec {
            continue;
        }
        let extra = build_long_happy_break_clauses(&cnf_free, &int_happy, min_consec);
        if extra.is_empty() {
            continue;
        }
        if let Ok(SatOutcome::Sat { step_flips, .. }) =
            solve_cnf(ps, t0, t_target, &cnf_free, &extra, budget)
        {
            best_free_flips = Some(step_flips);
            break;
        }
    }

    let free_flips = best_free_flips?;
    match compute_unsat_core_hitlist(ps, t0, t_target, ell_star, &free_flips, budget) {
        CoreHitlist::Core { core_flips, .. } if !core_flips.is_empty() => {
            Some((free_flips, core_flips))
        }
        _ => None,
    }
}

/// Result of running the full differential Conjecture 3 oracle on an instance `(S, T0, T_target)`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvalReport {
    pub n: usize,
    pub hull_size: usize,
    pub interior_happy_count: usize,
    pub crossing_lb: usize,
    pub ell_free: Option<usize>,
    pub skipped_trivial: bool,
    pub budget_exceeded: bool,
    /// True ONLY if `SAT_free(ell*)` is SAT AND `SAT_happy(ell*)` is UNSAT (confirmed by Cert CNF!).
    pub is_counterexample: bool,
    /// Did the unconstrained `SAT_free(ell*)` solution naturally break an interior happy edge?
    pub natural_breaks_happy: bool,
    pub natural_broken_count: usize,
    /// Longest run of consecutive intermediate states an interior happy edge stays broken in natural `SAT_free`.
    pub natural_max_consec_broken: usize,
    /// Can `SAT_free(ell*)` be forced to break at least one interior happy edge?
    pub can_force_happy_break: bool,
    /// Can `SAT_free(ell*)` be forced to break an interior happy edge for >= 4 consecutive intermediate states?
    pub can_force_long_happy_break: bool,
    /// Number of happy-backbone quads (forced in EVERY happy-preserving path of length <= ell*).
    #[serde(default)]
    pub happy_backbone_count: usize,
    /// Number of critical gap quads (forced in EVERY happy path, avoidable in SAT_free).
    #[serde(default)]
    pub crit_all: usize,
    /// Number of NON-TRIVIAL critical gap quads (`not (old in T0 and new in T1)`).
    #[serde(default)]
    pub crit_nontriv: usize,
    /// Number of GP-UNENTAILED critical gap quads (#31): non-trivial critical gap quads with at least
    /// 1 CCW turn NOT directly required nor 5-point Grassmann–Plücker entailed by `req(P_free)`!
    #[serde(default)]
    pub crit_unentailed: usize,
    /// True iff `SAT_happy(ell*)` CANNOT succeed using only quads of the happy-breaking path `P_free`
    /// (i.e. a genuine UNSAT assumption core `Core ⊆ AllQuads \ Quads(P_free)` exists!).
    #[serde(default)]
    pub core_exists: bool,
    /// Shrunk size `|Core|` of the UNSAT backbone quad hitlist (`Some(0)` => counterexample;
    /// `Some(1)` => single critical gap quad; `None` => NoCore or not probed).
    #[serde(default)]
    pub core_size: Option<usize>,
    pub free_stats: SolveStatsReport,
    pub happy_stats: SolveStatsReport,
    /// Optional witness path (raw edges per state & flips per step) when SAT_free succeeds.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub free_states_raw: Option<Vec<Vec<[usize; 2]>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub free_flips_raw: Option<Vec<Vec<[usize; 4]>>>,
}

#[derive(Debug, Clone, Copy)]
pub struct EvalOptions {
    pub max_ell: usize,
    /// Minimum `ell*` required to run `SAT_happy(ell*)` (Theorem B proves Conjecture 3 for all `ell* <= 4`,
    /// so production search uses `5`; `3` skips only `ell* <= 2`; `0` evaluates everything).
    pub min_ell_for_happy_check: usize,
    /// Probe whether `SAT_free(ell*)` admits ANY path breaking an interior happy edge (and >= 4 consecutive rounds).
    pub probe_happy_affinity: bool,
    /// Compute exact combinatorial structural metrics (`crit_all`, `crit_nontriv`, and UNSAT-core hitlist `|Core|`).
    pub probe_core_and_crit: bool,
    /// Include witness paths in `EvalReport`.
    pub include_witness: bool,
    pub budget: SolveBudget,
}

impl Default for EvalOptions {
    fn default() -> Self {
        Self {
            max_ell: 14,
            min_ell_for_happy_check: 6, // Theorem C (#41): Conjecture 3 holds for all ell <= 5!
            probe_happy_affinity: true,
            probe_core_and_crit: true,
            include_witness: false,
            budget: SolveBudget::search_default(),
        }
    }
}

/// Core differential oracle:
/// 1. Finds exact `ell* = d_p^free(T0, T_target)` via Search CNF.
/// 2. Skips if `ell* < opts.min_ell_for_happy_check` (Theorem B: Conjecture 3 holds for all `ell* <= 4`)
///    or if there are 0 interior happy edges.
/// 3. Checks `SAT_happy(ell*)`.
///    - If UNSAT: IMMEDIATELY double-checks with Certification CNF (NO Clause 6/7, unlimited budget)
///      before declaring `is_counterexample = true`!
/// 4. If `opts.probe_happy_affinity`, checks long-duration (`>= 4` consec) happy-break affinity.
/// 5. If `opts.probe_core_and_crit`, computes exact `crit_all`, `crit_nontriv` (Critical Gap Quads)
///    and UNSAT-core hitlist `|Core|` (`Core ⊆ AllQuads \ Quads(P_free)`).
pub fn evaluate_instance(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    opts: EvalOptions,
) -> Result<EvalReport, String> {
    let int_happy = t0.interior_happy_edges(t_target, ps);
    let crossing_lb = crossing_lower_bound(ps, t0, t_target);

    let mut report = EvalReport {
        n: ps.n,
        hull_size: ps.hull.len(),
        interior_happy_count: int_happy.len(),
        crossing_lb,
        ell_free: None,
        skipped_trivial: false,
        budget_exceeded: false,
        is_counterexample: false,
        natural_breaks_happy: false,
        natural_broken_count: 0,
        natural_max_consec_broken: 0,
        can_force_happy_break: false,
        can_force_long_happy_break: false,
        happy_backbone_count: 0,
        crit_all: 0,
        crit_nontriv: 0,
        crit_unentailed: 0,
        core_exists: false,
        core_size: None,
        free_stats: SolveStatsReport::default(),
        happy_stats: SolveStatsReport::default(),
        free_states_raw: None,
        free_flips_raw: None,
    };

    if t0 == t_target {
        report.ell_free = Some(0);
        report.skipped_trivial = opts.min_ell_for_happy_check > 0;
        return Ok(report);
    }

    // Step 1: Find exact ell* = d_p^free via Search CNF
    let start_ell = crossing_lb.max(1);
    let mut found_free: Option<(
        usize,
        BuiltCnf,
        Vec<Triangulation>,
        Vec<Vec<usize>>,
        SolveStatsReport,
    )> = None;

    for ell in start_ell..=opts.max_ell {
        let cnf_free = build_search_cnf(ps, t0, t_target, ell, false);
        match solve_cnf(ps, t0, t_target, &cnf_free, &[], opts.budget)? {
            SatOutcome::Sat {
                states,
                step_flips,
                stats,
            } => {
                found_free = Some((ell, cnf_free, states, step_flips, stats));
                break;
            }
            SatOutcome::Unsat { .. } => continue,
            SatOutcome::BudgetExceeded { stats } => {
                report.budget_exceeded = true;
                report.free_stats = stats;
                return Ok(report);
            }
        }
    }

    let Some((ell_star, cnf_free, free_states, free_flips, free_stats)) = found_free else {
        report.budget_exceeded = true;
        return Ok(report);
    };

    report.ell_free = Some(ell_star);
    report.free_stats = free_stats;

    let broken = count_broken_interior_happy(ps, t0, t_target, &free_states);
    let max_consec = max_consecutive_broken_happy(ps, t0, t_target, &free_states);
    report.natural_broken_count = broken;
    report.natural_breaks_happy = broken > 0;
    report.natural_max_consec_broken = max_consec;

    if opts.include_witness {
        report.free_states_raw = Some(free_states.iter().map(|s| s.to_raw_edges(ps)).collect());
        report.free_flips_raw = Some(
            free_flips
                .iter()
                .map(|step| {
                    step.iter()
                        .map(|&fl_idx| {
                            let f = ps.flips[fl_idx];
                            [f.old_u, f.old_v, f.new_u, f.new_v]
                        })
                        .collect()
                })
                .collect(),
        );
    }

    // Prune provably impossible distances (ell* <= 4 by Theorem B, or <= 2) or zero interior happy edges
    if ell_star < opts.min_ell_for_happy_check || int_happy.is_empty() {
        report.skipped_trivial = true;
        return Ok(report);
    }

    // Step 2: Check SAT_happy(ell*) using Search CNF
    let cnf_happy = build_search_cnf(ps, t0, t_target, ell_star, true);
    match solve_cnf(ps, t0, t_target, &cnf_happy, &[], opts.budget)? {
        SatOutcome::Sat {
            step_flips: happy_flips,
            stats,
            ..
        } => {
            report.happy_stats = stats;
            // Step 3: Probe happy-break affinity & >= 5 consecutive-round breaks (Theorem C threshold!)
            let probe_budget = SolveBudget {
                conflict_limit: opts.budget.conflict_limit.map(|c| c.min(12_000)),
                time_limit_ms: opts.budget.time_limit_ms.map(|t| t.min(500)),
            };
            let long_thresh = if opts.min_ell_for_happy_check >= 6 { 5 } else { 4 };
            let mut break_free_flips: Option<Vec<Vec<usize>>> = None;

            if report.natural_max_consec_broken >= long_thresh {
                report.can_force_happy_break = true;
                report.can_force_long_happy_break = true;
                break_free_flips = Some(free_flips.clone());
            } else if opts.probe_happy_affinity {
                if ell_star > long_thresh {
                    let long_extra =
                        build_long_happy_break_clauses(&cnf_free, &int_happy, long_thresh);
                    if !long_extra.is_empty() {
                        if let Ok(SatOutcome::Sat { step_flips, .. }) =
                            solve_cnf(ps, t0, t_target, &cnf_free, &long_extra, probe_budget)
                        {
                            report.can_force_long_happy_break = true;
                            report.can_force_happy_break = true;
                            break_free_flips = Some(step_flips);
                        }
                    }
                }
                if !report.can_force_happy_break {
                    if report.natural_breaks_happy {
                        report.can_force_happy_break = true;
                        break_free_flips = Some(free_flips.clone());
                    } else if ell_star >= 2 {
                        let any_extra = build_long_happy_break_clauses(&cnf_free, &int_happy, 1);
                        if !any_extra.is_empty() {
                            if let Ok(SatOutcome::Sat { step_flips, .. }) =
                                solve_cnf(ps, t0, t_target, &cnf_free, &any_extra, probe_budget)
                            {
                                report.can_force_happy_break = true;
                                break_free_flips = Some(step_flips);
                            }
                        }
                    }
                }
            } else if report.natural_breaks_happy {
                report.can_force_happy_break = true;
                break_free_flips = Some(free_flips.clone());
            }

            // Step 4: Exact combinatorial structural metrics (Critical Gap Quads + UNSAT-Core Hitlist |Core|)
            if opts.probe_core_and_crit && report.can_force_happy_break {
                let cg = compute_critical_gap_quads(
                    ps,
                    t0,
                    t_target,
                    ell_star,
                    &happy_flips,
                    probe_budget,
                );
                report.happy_backbone_count = cg.happy_backbone_count;
                report.crit_all = cg.crit_all_flips.len();
                report.crit_nontriv = cg.crit_nontriv_flips.len();
                report.crit_unentailed = cg.crit_unentailed_flips.len();

                if report.crit_nontriv > 0 {
                    // Any non-trivial critical gap quad immediately certifies |Core| == 1!
                    report.core_exists = true;
                    report.core_size = Some(1);
                } else if let Some(ref p_free) = break_free_flips {
                    match compute_unsat_core_hitlist(
                        ps,
                        t0,
                        t_target,
                        ell_star,
                        p_free,
                        probe_budget,
                    ) {
                        CoreHitlist::Core { core_flips, .. } => {
                            report.core_exists = true;
                            report.core_size = Some(core_flips.len());
                        }
                        CoreHitlist::NoCore | CoreHitlist::BudgetExceeded => {}
                    }
                }
            }
        }
        SatOutcome::Unsat { stats } => {
            report.happy_stats = stats;
            // CRITICAL DOUBLE-CHECK: Verify UNSAT on minimal Certification CNF with unlimited budget!
            let cert_cnf = build_cert_cnf(ps, t0, t_target, ell_star, true);
            match solve_cnf(ps, t0, t_target, &cert_cnf, &[], SolveBudget::UNLIMITED)? {
                SatOutcome::Unsat { .. } => {
                    report.is_counterexample = true;
                    report.can_force_happy_break = true;
                    report.can_force_long_happy_break = true;
                    report.core_exists = true;
                    report.core_size = Some(0);
                    report.free_states_raw =
                        Some(free_states.iter().map(|s| s.to_raw_edges(ps)).collect());
                    report.free_flips_raw = Some(
                        free_flips
                            .iter()
                            .map(|step| {
                                step.iter()
                                    .map(|&fl_idx| {
                                        let f = ps.flips[fl_idx];
                                        [f.old_u, f.old_v, f.new_u, f.new_v]
                                    })
                                    .collect()
                            })
                            .collect(),
                    );
                }
                SatOutcome::Sat { .. } => {
                    return Err(
                        "BUG DETECTED: Search CNF returned UNSAT but Certification CNF returned SAT!"
                            .into(),
                    );
                }
                SatOutcome::BudgetExceeded { .. } => {
                    report.budget_exceeded = true;
                }
            }
        }
        SatOutcome::BudgetExceeded { stats } => {
            report.happy_stats = stats;
            report.budget_exceeded = true;
        }
    }

    Ok(report)
}

/// Locate a binary in `./tools/bin/<name>` or `../tools/bin/<name>`.
pub fn find_tool_binary(name: &str) -> Option<PathBuf> {
    let candidates = [
        PathBuf::from(format!("./tools/bin/{}", name)),
        PathBuf::from(format!("../tools/bin/{}", name)),
        PathBuf::from(format!(
            "/home/pacocha/personal/parallel-flip_happy_edge/tools/bin/{}",
            name
        )),
    ];
    candidates.into_iter().find(|p| p.exists())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CadicalLratResult {
    pub status: String,
    pub exit_code: i32,
    pub cnf_path: String,
    pub lrat_path: String,
    pub ascii_lrat: bool,
    pub lrat_trim_verified: Option<bool>,
}

/// Invoke external CaDiCaL binary (`./tools/bin/cadical --lrat --no-factor [--no-binary] <cnf> <lrat>`)
/// and optionally verify the emitted LRAT proof with `./tools/bin/lrat-trim`.
pub fn run_cadical_lrat(
    cnf_path: &Path,
    lrat_path: &Path,
    ascii_lrat: bool,
    cadical_bin: Option<&Path>,
    verify_with_lrat_trim: bool,
) -> Result<CadicalLratResult, String> {
    let bin = match cadical_bin {
        Some(p) => p.to_path_buf(),
        None => find_tool_binary("cadical")
            .ok_or_else(|| "Could not find ./tools/bin/cadical binary".to_string())?,
    };

    let mut cmd = Command::new(&bin);
    cmd.arg("--lrat").arg("--no-factor");
    if ascii_lrat {
        cmd.arg("--no-binary");
    }
    cmd.arg(cnf_path).arg(lrat_path);

    let output = cmd
        .output()
        .map_err(|e| format!("Failed to spawn {}: {}", bin.display(), e))?;
    let code = output.status.code().unwrap_or(-1);
    let status = match code {
        10 => "SAT".to_string(),
        20 => "UNSAT".to_string(),
        other => format!("OTHER({})", other),
    };

    let lrat_trim_verified = if verify_with_lrat_trim && code == 20 {
        if let Some(trim_bin) = find_tool_binary("lrat-trim") {
            let trim_out = Command::new(&trim_bin)
                .arg(cnf_path)
                .arg(lrat_path)
                .output()
                .map_err(|e| format!("Failed to spawn lrat-trim: {}", e))?;
            let stdout = String::from_utf8_lossy(&trim_out.stdout);
            let ok = trim_out.status.code() == Some(20) && stdout.contains("s VERIFIED");
            Some(ok)
        } else {
            None
        }
    } else {
        None
    };

    Ok(CadicalLratResult {
        status,
        exit_code: code,
        cnf_path: cnf_path.display().to_string(),
        lrat_path: lrat_path.display().to_string(),
        ascii_lrat,
        lrat_trim_verified,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flip::bfs_parallel_distance;
    use crate::geom::{random_point_set, random_triangulation};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn test_cadical_assumptions_and_failed_core() {
        let mut s = InProcessCadical::new();
        // (1 ∨ 2), (-1 ∨ 2), (-2 ∨ 3) => forces 2 and 3; assuming -3 and 4 gives UNSAT with core {-3}
        s.add_clause(&[1, 2]);
        s.add_clause(&[-1, 2]);
        s.add_clause(&[-2, 3]);
        assert_eq!(s.solve_with_assumps(&[-3, 4]), 20);
        assert!(s.failed(-3));
        assert!(!s.failed(4));
        // Incremental re-solve without -3 succeeds
        assert_eq!(s.solve_with_assumps(&[4]), 10);
        assert!(s.val_true(3));
        assert!(s.val_true(4));
    }

    #[test]
    fn test_cadical_version_inprocess() {
        let ver = InProcessCadical::version();
        assert!(ver.starts_with("3."), "Expected CaDiCaL 3.x, got {}", ver);
    }

    #[test]
    fn test_sat_matches_bfs_search_and_cert_nonconvex() {
        let mut rng = StdRng::seed_from_u64(202601);
        for case_idx in 0..25 {
            let n = if case_idx % 2 == 0 { 6 } else { 7 };
            let ps = random_point_set(n, 200, true, &mut rng);
            let t0 = random_triangulation(&ps, &mut rng);
            let t1 = random_triangulation(&ps, &mut rng);

            let bfs_free = bfs_parallel_distance(&ps, &t0, &t1, false).unwrap().distance;
            let bfs_happy = bfs_parallel_distance(&ps, &t0, &t1, true).unwrap().distance;

            let sat_search_free = exact_sat_distance(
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
            let sat_search_happy = exact_sat_distance(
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
            let sat_cert_free = exact_sat_distance(
                &ps,
                &t0,
                &t1,
                false,
                CnfKind::Cert,
                10,
                SolveBudget::UNLIMITED,
            )
            .unwrap()
            .unwrap()
            .0;
            let sat_cert_happy = exact_sat_distance(
                &ps,
                &t0,
                &t1,
                true,
                CnfKind::Cert,
                10,
                SolveBudget::UNLIMITED,
            )
            .unwrap()
            .unwrap()
            .0;

            assert_eq!(bfs_free, sat_search_free, "case {} free search mismatch", case_idx);
            assert_eq!(bfs_free, sat_cert_free, "case {} free cert mismatch", case_idx);
            assert_eq!(bfs_happy, sat_search_happy, "case {} happy search mismatch", case_idx);
            assert_eq!(bfs_happy, sat_cert_happy, "case {} happy cert mismatch", case_idx);
        }
    }

    #[test]
    fn test_noop_padding_cert_cnf_sat_above_distance() {
        let pts = vec![
            crate::geom::Point::new(0, 0),
            crate::geom::Point::new(10, 0),
            crate::geom::Point::new(10, 10),
            crate::geom::Point::new(0, 10),
        ];
        let ps = PointSet::new(pts).unwrap();
        let t0 = Triangulation::from_raw_edges(&ps, &[[0, 1], [1, 2], [2, 3], [0, 3], [0, 2]]).unwrap();
        let t1 = Triangulation::from_raw_edges(&ps, &[[0, 1], [1, 2], [2, 3], [0, 3], [1, 3]]).unwrap();

        for ell in [1, 2, 3] {
            let cnf = build_cert_cnf(&ps, &t0, &t1, ell, true);
            let out = solve_cnf(&ps, &t0, &t1, &cnf, &[], SolveBudget::UNLIMITED).unwrap();
            assert!(
                matches!(out, SatOutcome::Sat { .. }),
                "ell={} should be SAT via no-op padding",
                ell
            );
        }
    }
}
