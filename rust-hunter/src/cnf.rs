use crate::flip::verify_parallel_path;
use crate::geom::{PointSet, Triangulation};
use serde::{Deserialize, Serialize};
use std::fmt::Write as FmtWrite;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CnfKind {
    Search,
    Cert,
}

#[derive(Debug, Clone)]
pub struct BuiltCnf {
    pub kind: CnfKind,
    pub ell: usize,
    pub lock_happy: bool,
    pub num_vars: usize,
    /// Clauses with 1-based signed DIMACS literals (+v / -v).
    /// An empty clause `vec![]` signals immediate UNSAT.
    pub clauses: Vec<Vec<i32>>,
    /// `edge_vars[i][e]` = `Some(1-based var)` if edge `e` is instantiated at step `i`, else `None` (pruned = False).
    pub edge_vars: Vec<Vec<Option<i32>>>,
    /// `flip_vars[i][fl]` = `Some(1-based var)` if flip `fl` is instantiated at step `i`, else `None` (pruned = False).
    pub flip_vars: Vec<Vec<Option<i32>>>,
    pub num_edges: usize,
    pub num_flips: usize,
    pub happy_edges: Vec<usize>,
}

/// Sidecar metadata describing the exact DIMACS variable mapping of a Certification CNF,
/// for cross-checking against Lean 4 (`Soundness.lean`) and Python (`verify_independent.py`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertVarMapJson {
    pub n: usize,
    pub num_edges: usize,
    pub num_flips: usize,
    pub ell: usize,
    pub lock_happy: bool,
    pub num_vars: usize,
    pub num_clauses: usize,
    pub var_edge_formula: String,
    pub var_flip_formula: String,
    pub canonical_edges: Vec<[usize; 2]>,
    pub canonical_flips: Vec<[usize; 4]>,
    pub happy_edges: Vec<[usize; 2]>,
}

impl BuiltCnf {
    #[inline]
    pub fn has_empty_clause(&self) -> bool {
        self.clauses.iter().any(|c| c.is_empty())
    }

    /// Format as standard DIMACS CNF string.
    pub fn to_dimacs(&self, ps: &PointSet, include_comments: bool) -> String {
        let mut out = String::with_capacity(self.clauses.len() * 16 + 256);
        if include_comments {
            let _ = writeln!(
                out,
                "c rust-hunter {:?} CNF | n={} M={} K={} ell={} lock_happy={}",
                self.kind, ps.n, self.num_edges, self.num_flips, self.ell, self.lock_happy
            );
            if self.kind == CnfKind::Cert {
                let _ = writeln!(
                    out,
                    "c var_edge(i, e_idx) = 1 + i * {} + e_idx   (i in 0..={}, e_idx in 0..{})",
                    self.num_edges, self.ell, self.num_edges
                );
                let _ = writeln!(
                    out,
                    "c var_flip(i, fl_idx) = 1 + {} + i * {} + fl_idx   (i in 0..{}, fl_idx in 0..{})",
                    (self.ell + 1) * self.num_edges,
                    self.num_flips,
                    self.ell,
                    self.num_flips
                );
            }
        }
        let _ = writeln!(out, "p cnf {} {}", self.num_vars, self.clauses.len());
        for cl in &self.clauses {
            for &lit in cl {
                let _ = write!(out, "{} ", lit);
            }
            out.push_str("0\n");
        }
        out
    }

    /// Produce deterministic sidecar JSON metadata for Certification CNF variable mapping.
    pub fn to_var_map_json(&self, ps: &PointSet) -> CertVarMapJson {
        CertVarMapJson {
            n: ps.n,
            num_edges: self.num_edges,
            num_flips: self.num_flips,
            ell: self.ell,
            lock_happy: self.lock_happy,
            num_vars: self.num_vars,
            num_clauses: self.clauses.len(),
            var_edge_formula: format!("1 + i * {} + e_idx", self.num_edges),
            var_flip_formula: format!(
                "1 + {} + i * {} + fl_idx",
                (self.ell + 1) * self.num_edges,
                self.num_flips
            ),
            canonical_edges: ps.edges.iter().map(|&(u, v)| [u, v]).collect(),
            canonical_flips: ps
                .flips
                .iter()
                .map(|f| [f.old_u, f.old_v, f.new_u, f.new_v])
                .collect(),
            happy_edges: self
                .happy_edges
                .iter()
                .map(|&e| {
                    let (u, v) = ps.edges[e];
                    [u, v]
                })
                .collect(),
        }
    }

    /// Decode a SAT model into `(states, step_flips)` and immediately run the independent
    /// non-SAT geometric verifier `verify_parallel_path`.
    pub fn extract_and_verify_path(
        &self,
        ps: &PointSet,
        t0: &Triangulation,
        t_target: &Triangulation,
        val_fn: impl Fn(i32) -> bool,
    ) -> Result<(Vec<Triangulation>, Vec<Vec<usize>>), String> {
        let mut states = Vec::with_capacity(self.ell + 1);
        for i in 0..=self.ell {
            let mut edges = Vec::with_capacity(ps.expected_tri_edges);
            for e in 0..self.num_edges {
                if let Some(v) = self.edge_vars[i][e] {
                    if val_fn(v) {
                        edges.push(e);
                    }
                }
            }
            let tri = Triangulation::from_edge_indices(ps, edges)
                .map_err(|err| format!("SAT model state {} invalid triangulation: {}", i, err))?;
            states.push(tri);
        }

        let mut step_flips = Vec::with_capacity(self.ell);
        for i in 0..self.ell {
            let mut fls = Vec::new();
            for fl in 0..self.num_flips {
                if let Some(v) = self.flip_vars[i][fl] {
                    if val_fn(v) {
                        fls.push(fl);
                    }
                }
            }
            step_flips.push(fls);
        }

        verify_parallel_path(ps, &states, &step_flips, t0, t_target, self.lock_happy)?;
        Ok((states, step_flips))
    }
}

/// Build the minimal **Certification CNF** (`CNF_happy_cert` when `lock_happy == true`,
/// or minimal unconstrained CNF when `lock_happy == false`).
///
/// Strictly contains ONLY:
/// - Clause 1 (initial `i=0` and target `i=ell` edge states)
/// - Clause 2 (flip requires old diagonal + 4 boundary edges at step `i`)
/// - Clause 3 (flip adds new diagonal + preserves 4 boundary edges at step `i+1`)
/// - Clause 4 (flip removes old diagonal at step `i+1`)
/// - Clause 5 (BOTH directions: disappearing edge requires removing flip; appearing edge requires creating flip)
/// - When `lock_happy == true`:
///   - Unit clauses fixing every happy edge `h in T0 ∩ T_target` True at all steps `0..=ell`
///   - Unit clauses forbidding every edge properly crossing any happy edge at all steps `0..=ell`
///
/// NO Clause 6, NO Clause 7 (Theorem 1 pruning). Variable numbering and clause ordering are
/// deterministic and aligned bit-for-bit with `lean-cert/ParallelHappyEdge/Soundness.lean`.
pub fn build_cert_cnf(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell: usize,
    lock_happy: bool,
) -> BuiltCnf {
    let m = ps.num_edges();
    let k = ps.flips.len();
    let num_vars = (ell + 1) * m + ell * k;
    let happy_edges = t0.happy_edges(t_target);

    let var_edge = |i: usize, e: usize| -> i32 { (1 + i * m + e) as i32 };
    let var_flip = |i: usize, fl: usize| -> i32 { (1 + (ell + 1) * m + i * k + fl) as i32 };

    let mut edge_vars = vec![vec![None; m]; ell + 1];
    for i in 0..=ell {
        for e in 0..m {
            edge_vars[i][e] = Some(var_edge(i, e));
        }
    }
    let mut flip_vars = vec![vec![None; k]; ell];
    for i in 0..ell {
        for fl in 0..k {
            flip_vars[i][fl] = Some(var_flip(i, fl));
        }
    }

    let mut clauses: Vec<Vec<i32>> = Vec::with_capacity(2 * m + ell * (11 * k + 2 * m) + (ell + 1) * m);

    // Clause 1a: initial state i = 0
    for e in 0..m {
        let v = var_edge(0, e);
        if t0.has_edge(e) {
            clauses.push(vec![v]);
        } else {
            clauses.push(vec![-v]);
        }
    }

    // Clause 1b: target state i = ell
    for e in 0..m {
        let v = var_edge(ell, e);
        if t_target.has_edge(e) {
            clauses.push(vec![v]);
        } else {
            clauses.push(vec![-v]);
        }
    }

    // Clauses 2, 3, 4: flip implications
    for i in 0..ell {
        for (fl_idx, fl) in ps.flips.iter().enumerate() {
            let vf = var_flip(i, fl_idx);
            // Clause 2: flip requires old diagonal and 4 boundary edges at step i
            clauses.push(vec![-vf, var_edge(i, fl.old_edge)]);
            for &b in &fl.boundary {
                clauses.push(vec![-vf, var_edge(i, b)]);
            }
            // Clause 3: flip creates new diagonal and preserves 4 boundary edges at step i+1
            clauses.push(vec![-vf, var_edge(i + 1, fl.new_edge)]);
            for &b in &fl.boundary {
                clauses.push(vec![-vf, var_edge(i + 1, b)]);
            }
            // Clause 4: flip removes old diagonal at step i+1
            clauses.push(vec![-vf, -var_edge(i + 1, fl.old_edge)]);
        }
    }

    // Clause 5: BOTH directions (disappearing & appearing edges require flips)
    for i in 0..ell {
        for e in 0..m {
            // 5a: disappearing: e(i, e) ∧ ¬e(i+1, e) => ∨_{old(fl)=e} f(i, fl)
            let mut cl_dis = Vec::with_capacity(2 + ps.flips_removing[e].len());
            cl_dis.push(-var_edge(i, e));
            cl_dis.push(var_edge(i + 1, e));
            for &fl_idx in &ps.flips_removing[e] {
                cl_dis.push(var_flip(i, fl_idx));
            }
            clauses.push(cl_dis);

            // 5b: appearing: ¬e(i, e) ∧ e(i+1, e) => ∨_{new(fl)=e} f(i, fl)
            let mut cl_app = Vec::with_capacity(2 + ps.flips_creating[e].len());
            cl_app.push(var_edge(i, e));
            cl_app.push(-var_edge(i + 1, e));
            for &fl_idx in &ps.flips_creating[e] {
                cl_app.push(var_flip(i, fl_idx));
            }
            clauses.push(cl_app);
        }
    }

    // Happy-edge constraints (when lock_happy == true)
    if lock_happy {
        // H1: every happy edge fixed True at all steps 0..=ell
        for i in 0..=ell {
            for &h in &happy_edges {
                clauses.push(vec![var_edge(i, h)]);
            }
        }
        // H2: every edge strictly crossing any happy edge fixed False at all steps 0..=ell
        let mut crosses_happy = vec![false; m];
        for e in 0..m {
            if happy_edges.iter().any(|&h| ps.crosses(e, h)) {
                crosses_happy[e] = true;
            }
        }
        for i in 0..=ell {
            for e in 0..m {
                if crosses_happy[e] {
                    clauses.push(vec![-var_edge(i, e)]);
                }
            }
        }
    }

    BuiltCnf {
        kind: CnfKind::Cert,
        ell,
        lock_happy,
        num_vars,
        clauses,
        edge_vars,
        flip_vars,
        num_edges: m,
        num_flips: k,
        happy_edges,
    }
}

/// Build the high-speed **Search CNF** (Shadoks Clauses 1–5 + Clause 6 triangle-conflict binary
/// exclusions + Clause 7 Theorem 1 crossing-number pruning).
///
/// Theorem 1 crossing-number pruning:
/// Instantiate edge variable `e(u, v, i)` ONLY if `uv` crosses strictly fewer than `2^i` edges of `T_0`
/// AND strictly fewer than `2^(ell - i)` edges of `T_target` (and in happy mode, does not properly
/// cross any happy edge). Prune any flip variable using a pruned edge (or flipping a happy edge).
pub fn build_search_cnf(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    ell: usize,
    lock_happy: bool,
) -> BuiltCnf {
    let m = ps.num_edges();
    let k = ps.flips.len();
    let happy_edges = t0.happy_edges(t_target);

    let mut is_happy = vec![false; m];
    for &h in &happy_edges {
        is_happy[h] = true;
    }
    let mut crosses_happy = vec![false; m];
    if lock_happy {
        for e in 0..m {
            if happy_edges.iter().any(|&h| ps.crosses(e, h)) {
                crosses_happy[e] = true;
            }
        }
    }

    // Precompute exact crossing numbers chi_0(e) and chi_target(e)
    let mut chi0 = vec![0usize; m];
    let mut chi1 = vec![0usize; m];
    for e in 0..m {
        chi0[e] = ps.crossing_count(e, t0);
        chi1[e] = ps.crossing_count(e, t_target);
    }

    // Allocate compact 1-based DIMACS variables only for surviving (unpruned) edge and flip vars
    let mut next_var: i32 = 1;
    let mut edge_vars = vec![vec![None; m]; ell + 1];
    for i in 0..=ell {
        let lim0: usize = if i >= 30 { usize::MAX } else { 1usize << i };
        let lim1: usize = if (ell - i) >= 30 {
            usize::MAX
        } else {
            1usize << (ell - i)
        };
        for e in 0..m {
            if chi0[e] < lim0 && chi1[e] < lim1 && !(lock_happy && crosses_happy[e]) {
                edge_vars[i][e] = Some(next_var);
                next_var += 1;
            }
        }
    }

    // Theorem 1 immediate UNSAT check: if any edge of T_0 is pruned at i=0,
    // or any edge of T_target is pruned at i=ell, no length-ell path can exist.
    let impossible = t0.edges.iter().any(|&e| edge_vars[0][e].is_none())
        || t_target.edges.iter().any(|&e| edge_vars[ell][e].is_none());
    if impossible {
        return BuiltCnf {
            kind: CnfKind::Search,
            ell,
            lock_happy,
            num_vars: (next_var - 1) as usize,
            clauses: vec![vec![]], // empty clause => immediate UNSAT
            edge_vars,
            flip_vars: vec![vec![None; k]; ell],
            num_edges: m,
            num_flips: k,
            happy_edges,
        };
    }

    let mut flip_vars = vec![vec![None; k]; ell];
    let mut alive_flips_at: Vec<Vec<usize>> = vec![Vec::new(); ell];
    for i in 0..ell {
        for (fl_idx, fl) in ps.flips.iter().enumerate() {
            if lock_happy && is_happy[fl.old_edge] {
                continue;
            }
            if edge_vars[i][fl.old_edge].is_none() || edge_vars[i + 1][fl.new_edge].is_none() {
                continue;
            }
            let b_ok = fl
                .boundary
                .iter()
                .all(|&b| edge_vars[i][b].is_some() && edge_vars[i + 1][b].is_some());
            if !b_ok {
                continue;
            }
            flip_vars[i][fl_idx] = Some(next_var);
            next_var += 1;
            alive_flips_at[i].push(fl_idx);
        }
    }

    let num_vars = (next_var - 1) as usize;
    let mut clauses: Vec<Vec<i32>> = Vec::new();

    // Clause 1a: i = 0 (all non-edges of T_0 have chi0 >= 1 = 2^0, so only T_0 edges are alive)
    for &e in &t0.edges {
        clauses.push(vec![edge_vars[0][e].unwrap()]);
    }
    // Clause 1b: i = ell (all non-edges of T_target have chi1 >= 1 = 2^0, so only T_target edges are alive)
    for &e in &t_target.edges {
        clauses.push(vec![edge_vars[ell][e].unwrap()]);
    }

    // Happy-edge unit clauses at intermediate steps (0 and ell already fixed True by C1a/C1b)
    if lock_happy {
        for i in 1..ell {
            for &h in &happy_edges {
                if let Some(vh) = edge_vars[i][h] {
                    clauses.push(vec![vh]);
                }
            }
        }
    }

    // Clauses 2, 3, 4 for alive flips
    for i in 0..ell {
        for &fl_idx in &alive_flips_at[i] {
            let fl = ps.flips[fl_idx];
            let vf = flip_vars[i][fl_idx].unwrap();
            // Clause 2
            clauses.push(vec![-vf, edge_vars[i][fl.old_edge].unwrap()]);
            for &b in &fl.boundary {
                clauses.push(vec![-vf, edge_vars[i][b].unwrap()]);
            }
            // Clause 3
            clauses.push(vec![-vf, edge_vars[i + 1][fl.new_edge].unwrap()]);
            for &b in &fl.boundary {
                clauses.push(vec![-vf, edge_vars[i + 1][b].unwrap()]);
            }
            // Clause 4 (only needed if old_edge is alive at step i+1; otherwise already False)
            if let Some(vo1) = edge_vars[i + 1][fl.old_edge] {
                clauses.push(vec![-vf, -vo1]);
            }
        }
    }

    // Clause 5 (BOTH directions) with pruned variables substituted as False
    for i in 0..ell {
        for e in 0..m {
            // 5a: disappearing: (-e(i, e) ∨ e(i+1, e) ∨ ⋁_{old(fl)==e} f(i, fl))
            if let Some(v0) = edge_vars[i][e] {
                let mut cl = Vec::with_capacity(2 + ps.flips_removing[e].len());
                cl.push(-v0);
                if let Some(v1) = edge_vars[i + 1][e] {
                    cl.push(v1);
                }
                for &fl_idx in &ps.flips_removing[e] {
                    if let Some(vf) = flip_vars[i][fl_idx] {
                        cl.push(vf);
                    }
                }
                clauses.push(cl);
            }
            // 5b: appearing: (e(i, e) ∨ -e(i+1, e) ∨ ⋁_{new(fl)==e} f(i, fl))
            if let Some(v1) = edge_vars[i + 1][e] {
                let mut cl = Vec::with_capacity(2 + ps.flips_creating[e].len());
                cl.push(-v1);
                if let Some(v0) = edge_vars[i][e] {
                    cl.push(v0);
                }
                for &fl_idx in &ps.flips_creating[e] {
                    if let Some(vf) = flip_vars[i][fl_idx] {
                        cl.push(vf);
                    }
                }
                clauses.push(cl);
            }
        }
    }

    // Clause 6 (Search CNF only): explicit pairwise exclusion of conflicting flips at step i
    for i in 0..ell {
        for &fl1 in &alive_flips_at[i] {
            let vf1 = flip_vars[i][fl1].unwrap();
            for &fl2 in &ps.flip_conflicts[fl1] {
                if let Some(vf2) = flip_vars[i][fl2] {
                    clauses.push(vec![-vf1, -vf2]);
                }
            }
        }
    }

    BuiltCnf {
        kind: CnfKind::Search,
        ell,
        lock_happy,
        num_vars,
        clauses,
        edge_vars,
        flip_vars,
        num_edges: m,
        num_flips: k,
        happy_edges,
    }
}

/// Compute Theorem 1 exact crossing lower bound on `d_p^free(t0, t_target)`:
/// If `t0 == t_target`, returns 0. Otherwise returns minimum `ell >= 1` such that
/// every edge of `t0` crosses `< 2^ell` edges of `t_target` AND every edge of `t_target`
/// crosses `< 2^ell` edges of `t0`.
pub fn crossing_lower_bound(ps: &PointSet, t0: &Triangulation, t_target: &Triangulation) -> usize {
    if t0 == t_target {
        return 0;
    }
    let mut max_chi = 0usize;
    for &e in &t0.edges {
        max_chi = max_chi.max(ps.crossing_count(e, t_target));
    }
    for &e in &t_target.edges {
        max_chi = max_chi.max(ps.crossing_count(e, t0));
    }
    let mut ell = 1usize;
    while ell < 30 && (1usize << ell) <= max_chi {
        ell += 1;
    }
    ell
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::Point;

    #[test]
    fn test_cert_cnf_deterministic_var_numbering_4pt() {
        let pts = vec![
            Point::new(0, 0),
            Point::new(10, 0),
            Point::new(10, 10),
            Point::new(0, 10),
        ];
        let ps = PointSet::new(pts).unwrap();
        let t0 = Triangulation::from_raw_edges(&ps, &[[0, 1], [1, 2], [2, 3], [0, 3], [0, 2]]).unwrap();
        let t1 = Triangulation::from_raw_edges(&ps, &[[0, 1], [1, 2], [2, 3], [0, 3], [1, 3]]).unwrap();

        let cnf = build_cert_cnf(&ps, &t0, &t1, 1, true);
        // M = 6, K = 2, ell = 1 => num_vars = 2*6 + 1*2 = 14
        assert_eq!(cnf.num_edges, 6);
        assert_eq!(cnf.num_flips, 2);
        assert_eq!(cnf.num_vars, 14);
        assert_eq!(cnf.edge_vars[0][0], Some(1));
        assert_eq!(cnf.edge_vars[1][5], Some(12));
        assert_eq!(cnf.flip_vars[0][0], Some(13));
        assert_eq!(cnf.flip_vars[0][1], Some(14));

        // Verify DIMACS header matches clause count
        let dimacs = cnf.to_dimacs(&ps, true);
        assert!(dimacs.contains(&format!("p cnf 14 {}", cnf.clauses.len())));
    }
}
