use crate::geom::{is_empty_convex_quad, PointSet, Triangulation};
use std::collections::{HashMap, HashSet, VecDeque};

/// Independent non-SAT verifier for a single parallel flip step `t_curr --F--> t_next`.
/// Allows the no-op step (`flip_indices.is_empty()`), in which case `t_curr == t_next` is required.
pub fn verify_parallel_step(
    ps: &PointSet,
    t_curr: &Triangulation,
    flip_indices: &[usize],
    t_next: &Triangulation,
) -> Result<(), String> {
    ps.verify_triangulation(&t_curr.edges)
        .map_err(|e| format!("Invalid source triangulation: {}", e))?;

    if flip_indices.is_empty() {
        if t_curr != t_next {
            return Err("Empty parallel flip set must keep triangulation unchanged".into());
        }
        return Ok(());
    }

    let mut seen_flips = HashSet::with_capacity(flip_indices.len());
    let mut used_triangles: HashSet<[usize; 3]> = HashSet::with_capacity(flip_indices.len() * 2);
    let mut removed_edges: HashSet<usize> = HashSet::with_capacity(flip_indices.len());
    let mut added_edges: Vec<usize> = Vec::with_capacity(flip_indices.len());

    for &fl_idx in flip_indices {
        if fl_idx >= ps.flips.len() {
            return Err(format!(
                "Flip index {} out of range (K={})",
                fl_idx,
                ps.flips.len()
            ));
        }
        if !seen_flips.insert(fl_idx) {
            return Err(format!("Duplicate flip index {} in parallel step", fl_idx));
        }

        let fl = ps.flips[fl_idx];
        // Independently re-check geometric empty convex quadrilateral condition
        if !is_empty_convex_quad(&ps.points, fl.old_u, fl.old_v, fl.new_u, fl.new_v) {
            return Err(format!(
                "Flip {} ({},{})->({},{}) is not a valid empty convex quad",
                fl_idx, fl.old_u, fl.old_v, fl.new_u, fl.new_v
            ));
        }

        // Old diagonal and all 4 boundary edges must exist in t_curr
        if !t_curr.has_edge(fl.old_edge) {
            return Err(format!(
                "Flip {} old diagonal {:?} not present in current triangulation",
                fl_idx, ps.edges[fl.old_edge]
            ));
        }
        for &b in &fl.boundary {
            if !t_curr.has_edge(b) {
                return Err(format!(
                    "Flip {} boundary edge {:?} not present in current triangulation",
                    fl_idx, ps.edges[b]
                ));
            }
        }

        // Pairwise triangle-disjointness
        for &tri in &fl.triangles {
            if !used_triangles.insert(tri) {
                return Err(format!(
                    "Parallel flip conflict: triangle {:?} shared by multiple flips",
                    tri
                ));
            }
        }

        if !removed_edges.insert(fl.old_edge) {
            return Err(format!(
                "Parallel flip conflict: old edge {:?} flipped twice",
                ps.edges[fl.old_edge]
            ));
        }
        added_edges.push(fl.new_edge);
    }

    // Build exact resulting triangulation
    let mut expected: Vec<usize> = t_curr
        .edges
        .iter()
        .copied()
        .filter(|e| !removed_edges.contains(e))
        .collect();
    for ne in added_edges {
        if expected.contains(&ne) {
            return Err(format!(
                "New diagonal {:?} already present in triangulation",
                ps.edges[ne]
            ));
        }
        expected.push(ne);
    }
    expected.sort_unstable();

    if expected != t_next.edges {
        return Err("Resulting triangulation does not match exact parallel flip transition".into());
    }

    ps.verify_triangulation(&t_next.edges)
        .map_err(|e| format!("Resulting triangulation invalid: {}", e))?;

    Ok(())
}

/// Apply a verified parallel flip set to `t_curr`, returning `t_next`.
pub fn apply_parallel_flip(
    ps: &PointSet,
    t_curr: &Triangulation,
    flip_indices: &[usize],
) -> Result<Triangulation, String> {
    if flip_indices.is_empty() {
        return Ok(t_curr.clone());
    }
    let mut removed = HashSet::with_capacity(flip_indices.len());
    let mut added = Vec::with_capacity(flip_indices.len());
    for &fl_idx in flip_indices {
        if fl_idx >= ps.flips.len() {
            return Err(format!("Flip index {} out of range", fl_idx));
        }
        let fl = ps.flips[fl_idx];
        removed.insert(fl.old_edge);
        added.push(fl.new_edge);
    }
    let mut next_edges: Vec<usize> = t_curr
        .edges
        .iter()
        .copied()
        .filter(|e| !removed.contains(e))
        .collect();
    next_edges.extend(added);
    next_edges.sort_unstable();
    let t_next = Triangulation { edges: next_edges };
    verify_parallel_step(ps, t_curr, flip_indices, &t_next)?;
    Ok(t_next)
}

/// Independently verify an entire parallel flip path `states[0] -> ... -> states[ell]`.
/// If `require_happy` is true, also asserts every happy edge `e in t0 ∩ t_target`
/// is present in every intermediate state `states[i]`.
pub fn verify_parallel_path(
    ps: &PointSet,
    states: &[Triangulation],
    step_flips: &[Vec<usize>],
    t0: &Triangulation,
    t_target: &Triangulation,
    require_happy: bool,
) -> Result<(), String> {
    if states.len() != step_flips.len() + 1 {
        return Err(format!(
            "State count {} must equal step_flips.len() + 1 = {}",
            states.len(),
            step_flips.len() + 1
        ));
    }
    if states[0] != *t0 {
        return Err("Path initial state does not match t0".into());
    }
    if states.last().unwrap() != t_target {
        return Err("Path final state does not match t_target".into());
    }
    ps.verify_triangulation(&states[0].edges)?;

    for i in 0..step_flips.len() {
        verify_parallel_step(ps, &states[i], &step_flips[i], &states[i + 1])
            .map_err(|e| format!("Step {} failed verification: {}", i, e))?;
    }

    if require_happy {
        let happy = t0.happy_edges(t_target);
        for (i, st) in states.iter().enumerate() {
            for &h in &happy {
                if !st.has_edge(h) {
                    return Err(format!(
                        "Happy edge {:?} missing at step {}",
                        ps.edges[h], i
                    ));
                }
            }
        }
    }

    Ok(())
}

/// Returns all directed flip indices valid in `tri`.
/// If `locked_edges` is Some(mask), skips flips whose `old_edge` is locked (happy).
pub fn valid_unit_flips_in(
    ps: &PointSet,
    tri: &Triangulation,
    locked_edges: Option<&[bool]>,
) -> Vec<usize> {
    let m = ps.num_edges();
    let mut present = vec![false; m];
    for &e in &tri.edges {
        present[e] = true;
    }
    let mut res = Vec::new();
    for (fl_idx, fl) in ps.flips.iter().enumerate() {
        if !present[fl.old_edge] {
            continue;
        }
        if let Some(locked) = locked_edges {
            if locked[fl.old_edge] {
                continue;
            }
        }
        if present[fl.boundary[0]]
            && present[fl.boundary[1]]
            && present[fl.boundary[2]]
            && present[fl.boundary[3]]
        {
            res.push(fl_idx);
        }
    }
    res
}

/// Result of exact brute-force BFS over the triangulation parallel-flip graph.
#[derive(Debug, Clone)]
pub struct BfsResult {
    pub distance: usize,
    pub states: Vec<Triangulation>,
    pub step_flips: Vec<Vec<usize>>,
    pub states_visited: usize,
}

/// Exact brute-force BFS computing `d_p^free(t0, t_target)` (`lock_happy = false`)
/// or `d_p^happy(t0, t_target)` (`lock_happy = true`).
/// Intended for small point sets (e.g. `n <= 7`) as ground truth for Gate 1 verification.
pub fn bfs_parallel_distance(
    ps: &PointSet,
    t0: &Triangulation,
    t_target: &Triangulation,
    lock_happy: bool,
) -> Option<BfsResult> {
    if t0 == t_target {
        return Some(BfsResult {
            distance: 0,
            states: vec![t0.clone()],
            step_flips: vec![],
            states_visited: 1,
        });
    }

    let locked_mask: Option<Vec<bool>> = if lock_happy {
        let mut mask = vec![false; ps.num_edges()];
        for h in t0.happy_edges(t_target) {
            mask[h] = true;
        }
        Some(mask)
    } else {
        None
    };

    // Map each discovered triangulation -> (parent_idx, flips_used_from_parent, depth)
    let mut visited: HashMap<Triangulation, usize> = HashMap::new();
    let mut nodes: Vec<Triangulation> = Vec::new();
    let mut parents: Vec<Option<(usize, Vec<usize>)>> = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    visited.insert(t0.clone(), 0);
    nodes.push(t0.clone());
    parents.push(None);
    depths.push(0);
    queue.push_back(0);

    while let Some(curr_id) = queue.pop_front() {
        let curr_depth = depths[curr_id];
        let curr_tri = nodes[curr_id].clone();
        let cands = valid_unit_flips_in(ps, &curr_tri, locked_mask.as_deref());

        // Map triangles of candidate flips to local bit positions (<= 2n - 2 - h <= 64 for n <= 33)
        let mut tri_to_bit: HashMap<[usize; 3], u64> = HashMap::new();
        let mut cand_masks: Vec<u64> = Vec::with_capacity(cands.len());
        for &fl_idx in &cands {
            let fl = ps.flips[fl_idx];
            let mut mask = 0u64;
            for &t in &fl.triangles {
                let next_bit = tri_to_bit.len();
                assert!(next_bit < 64, "BFS supports up to 64 triangles");
                let bit = *tri_to_bit.entry(t).or_insert(1u64 << next_bit);
                mask |= bit;
            }
            cand_masks.push(mask);
        }

        // Enumerate all non-empty independent sets of cands via backtracking
        let mut chosen: Vec<usize> = Vec::new();
        let mut found_target_id: Option<usize> = None;

        fn dfs_indep(
            idx: usize,
            used_mask: u64,
            cands: &[usize],
            cand_masks: &[u64],
            chosen: &mut Vec<usize>,
            ps: &PointSet,
            curr_tri: &Triangulation,
            curr_id: usize,
            curr_depth: usize,
            t_target: &Triangulation,
            visited: &mut HashMap<Triangulation, usize>,
            nodes: &mut Vec<Triangulation>,
            parents: &mut Vec<Option<(usize, Vec<usize>)>>,
            depths: &mut Vec<usize>,
            queue: &mut VecDeque<usize>,
            found_target_id: &mut Option<usize>,
        ) {
            if found_target_id.is_some() {
                return;
            }
            if idx == cands.len() {
                if chosen.is_empty() {
                    return;
                }
                // Apply flips directly (fast path; verified on reconstructed shortest path)
                let mut next_edges: Vec<usize> = Vec::with_capacity(curr_tri.edges.len());
                for &e in &curr_tri.edges {
                    if !chosen.iter().any(|&fl_idx| ps.flips[fl_idx].old_edge == e) {
                        next_edges.push(e);
                    }
                }
                for &fl_idx in chosen.iter() {
                    next_edges.push(ps.flips[fl_idx].new_edge);
                }
                next_edges.sort_unstable();
                let next_tri = Triangulation { edges: next_edges };
                if !visited.contains_key(&next_tri) {
                    let next_id = nodes.len();
                    let is_target = next_tri == *t_target;
                    visited.insert(next_tri.clone(), next_id);
                    nodes.push(next_tri);
                    parents.push(Some((curr_id, chosen.clone())));
                    depths.push(curr_depth + 1);
                    if is_target {
                        *found_target_id = Some(next_id);
                    } else {
                        queue.push_back(next_id);
                    }
                }
                return;
            }

            // Branch 1: skip cands[idx]
            dfs_indep(
                idx + 1,
                used_mask,
                cands,
                cand_masks,
                chosen,
                ps,
                curr_tri,
                curr_id,
                curr_depth,
                t_target,
                visited,
                nodes,
                parents,
                depths,
                queue,
                found_target_id,
            );

            // Branch 2: take cands[idx] if triangle-disjoint
            if (used_mask & cand_masks[idx]) == 0 {
                chosen.push(cands[idx]);
                dfs_indep(
                    idx + 1,
                    used_mask | cand_masks[idx],
                    cands,
                    cand_masks,
                    chosen,
                    ps,
                    curr_tri,
                    curr_id,
                    curr_depth,
                    t_target,
                    visited,
                    nodes,
                    parents,
                    depths,
                    queue,
                    found_target_id,
                );
                chosen.pop();
            }
        }

        dfs_indep(
            0,
            0,
            &cands,
            &cand_masks,
            &mut chosen,
            ps,
            &curr_tri,
            curr_id,
            curr_depth,
            t_target,
            &mut visited,
            &mut nodes,
            &mut parents,
            &mut depths,
            &mut queue,
            &mut found_target_id,
        );

        if let Some(tid) = found_target_id {
            let mut rev_states = Vec::new();
            let mut rev_flips = Vec::new();
            let mut cur = tid;
            loop {
                rev_states.push(nodes[cur].clone());
                if let Some((p, ref fls)) = parents[cur] {
                    rev_flips.push(fls.clone());
                    cur = p;
                } else {
                    break;
                }
            }
            rev_states.reverse();
            rev_flips.reverse();
            let dist = rev_flips.len();
            // Always verify reconstructed BFS path independently
            verify_parallel_path(ps, &rev_states, &rev_flips, t0, t_target, lock_happy)
                .expect("BFS reconstructed path must pass independent verification");
            return Some(BfsResult {
                distance: dist,
                states: rev_states,
                step_flips: rev_flips,
                states_visited: nodes.len(),
            });
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::{random_point_set, random_triangulation, Point};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn test_noop_parallel_flip_allowed() {
        let pts = vec![
            Point::new(0, 0),
            Point::new(10, 0),
            Point::new(10, 10),
            Point::new(0, 10),
        ];
        let ps = PointSet::new(pts).unwrap();
        let t0 = Triangulation::from_raw_edges(&ps, &[[0, 1], [1, 2], [2, 3], [0, 3], [0, 2]]).unwrap();
        assert!(verify_parallel_step(&ps, &t0, &[], &t0).is_ok());

        // Path padded with no-op steps
        let t1 = Triangulation::from_raw_edges(&ps, &[[0, 1], [1, 2], [2, 3], [0, 3], [1, 3]]).unwrap();
        let fl = ps
            .flips
            .iter()
            .position(|f| f.old_edge == ps.edge_idx(0, 2) && f.new_edge == ps.edge_idx(1, 3))
            .unwrap();
        assert!(verify_parallel_path(
            &ps,
            &[t0.clone(), t1.clone(), t1.clone()],
            &[vec![fl], vec![]],
            &t0,
            &t1,
            false
        )
        .is_ok());
    }

    #[test]
    fn test_conflict_detection_on_shared_triangle() {
        // Convex pentagon: two diagonals share a triangle, cannot flip simultaneously
        let pts = vec![
            Point::new(0, 0),
            Point::new(4, 0),
            Point::new(5, 3),
            Point::new(2, 5),
            Point::new(-1, 3),
        ];
        let ps = PointSet::new(pts).unwrap();
        // Fan from vertex 0: diagonals (0,2) and (0,3) share triangle (0,2,3)
        let t0 = Triangulation::from_raw_edges(
            &ps,
            &[[0, 1], [1, 2], [2, 3], [3, 4], [0, 4], [0, 2], [0, 3]],
        )
        .unwrap();
        let valid = valid_unit_flips_in(&ps, &t0, None);
        assert_eq!(valid.len(), 2);
        // Attempting both simultaneously must fail
        assert!(apply_parallel_flip(&ps, &t0, &valid).is_err());
        // Each individually succeeds
        assert!(apply_parallel_flip(&ps, &t0, &[valid[0]]).is_ok());
        assert!(apply_parallel_flip(&ps, &t0, &[valid[1]]).is_ok());
    }

    #[test]
    fn test_simultaneous_disjoint_flips_hexagon() {
        // Regular-ish convex hexagon with central triangle (0,2,4) -> 3 ears (0,1,2), (2,3,4), (4,5,0)
        // Wait: flipping (0,2), (2,4), (0,4) all share central triangle (0,2,4), so only 1 can flip!
        // Instead use zig-zag triangulation: diagonals (0,2), (2,5), (3,5).
        // Quad for (0,2) is (0,1,2,5) = tris (0,1,2) & (0,2,5).
        // Quad for (3,5) is (2,3,4,5) = tris (2,3,5) & (3,4,5).
        // They share boundary edge (2,5) but NO triangle! So BOTH can flip simultaneously!
        let pts = vec![
            Point::new(0, 0),
            Point::new(4, -1),
            Point::new(8, 0),
            Point::new(9, 4),
            Point::new(5, 6),
            Point::new(1, 5),
        ];
        let ps = PointSet::new(pts).unwrap();
        let t0 = Triangulation::from_raw_edges(
            &ps,
            &[
                [0, 1],
                [1, 2],
                [2, 3],
                [3, 4],
                [4, 5],
                [0, 5],
                [0, 2],
                [2, 5],
                [3, 5],
            ],
        )
        .unwrap();
        let t_target = Triangulation::from_raw_edges(
            &ps,
            &[
                [0, 1],
                [1, 2],
                [2, 3],
                [3, 4],
                [4, 5],
                [0, 5],
                [1, 5],
                [2, 5],
                [2, 4],
            ],
        )
        .unwrap();
        let res = bfs_parallel_distance(&ps, &t0, &t_target, false).unwrap();
        assert_eq!(res.distance, 1);
        assert_eq!(res.step_flips[0].len(), 2);
        // Happy edge (2,5) is preserved too!
        let res_h = bfs_parallel_distance(&ps, &t0, &t_target, true).unwrap();
        assert_eq!(res_h.distance, 1);
    }

    #[test]
    fn test_bfs_symmetry_and_happy_bound_random() {
        let mut rng = StdRng::seed_from_u64(12345);
        for _ in 0..20 {
            let ps = random_point_set(6, 100, true, &mut rng);
            let t0 = random_triangulation(&ps, &mut rng);
            let t1 = random_triangulation(&ps, &mut rng);
            let free_fwd = bfs_parallel_distance(&ps, &t0, &t1, false).unwrap();
            let free_rev = bfs_parallel_distance(&ps, &t1, &t0, false).unwrap();
            assert_eq!(free_fwd.distance, free_rev.distance);
            let happy_fwd = bfs_parallel_distance(&ps, &t0, &t1, true).unwrap();
            assert!(happy_fwd.distance >= free_fwd.distance);
        }
    }
}
