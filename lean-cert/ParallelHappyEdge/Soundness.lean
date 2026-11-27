/-
  ParallelHappyEdge/Soundness.lean

  Minimal Certification CNF (`certCNF`) and One-Way Soundness Theorem.

  Exact canonical specification (aligned bit-for-bit with `rust-hunter/src/cnf.rs` `export-cert`):
  - Canonical edges `E = allEdges n`: `(u, v)` with `0 ≤ u < v < n` in lexicographical order,
    count `M = E.length = n * (n - 1) / 2`, 0-based index `eIdx`.
  - Canonical directed flips `F = allFlips S`: all empty convex quads `(u, v -> u2, v2)`
    sorted lexicographically by `(u, v, u2, v2)`, count `K = F.length`, 0-based index `flIdx`.
  - 0-based `Std.Sat.CNF Nat` variables (shifted by `+1` to 1-based DIMACS by `Std.Sat.CNF.dimacs`
    and `LRATCatcher.liftK`):
    - `edgeVar M i eIdx = i * M + eIdx` (`0 ≤ i ≤ ℓ`, `0 ≤ eIdx < M`)
    - `flipVar M K ℓ i flIdx = (ℓ + 1) * M + i * K + flIdx` (`0 ≤ i < ℓ`, `0 ≤ flIdx < K`)
  - Exact clause order (1-based LRAT clause IDs align 1-to-1 with `certClauses`):
    1. C1a (`i = 0`): for `eIdx in 0..M`, `[+e(0, e)]` if `e ∈ T₀` else `[-e(0, e)]`
    2. C1b (`i = ℓ`): for `eIdx in 0..M`, `[+e(ℓ, e)]` if `e ∈ T₁` else `[-e(ℓ, e)]`
    3. C2, C3, C4: for `i in 0..ℓ`, for `(q, flIdx)` in `flips.zipIdx`:
       - C2: `[-f, +e(i, old)]`, then `[-f, +e(i, b)]` for `b ∈ q.boundary`
       - C3: `[-f, +e(i+1, new)]`, then `[-f, +e(i+1, b)]` for `b ∈ q.boundary`
       - C4: `[-f, -e(i+1, old)]`
    4. C5: for `i in 0..ℓ`, for `(e, eIdx)` in `edges.zipIdx`:
       - C5a (disappearing): `[-e(i, e), +e(i+1, e), +f(i, fl)...]` (`old(fl) == e`, ascending `fl`)
       - C5b (appearing): `[+e(i, e), -e(i+1, e), +f(i, fl)...]` (`new(fl) == e`, ascending `fl`)
    5. Happy units:
       - H1: for `i in 0..=ℓ`, for `(e, eIdx)` in `edges.zipIdx` with `e ∈ T₀ ∩ T₁`: `[+e(i, e)]`
       - H2: for `i in 0..=ℓ`, for `(e, eIdx)` in `edges.zipIdx` crossing any `h ∈ T₀ ∩ T₁`: `[-e(i, e)]`

  Main theorem (`no_happy_path_of_unsat`):
    `(certCNF S T₀ T₁ ℓ).Unsat → ∀ k ≤ ℓ, ¬ ∃ p, HappyPreservingParallelPath S T₀ T₁ k p`
-/

import Std.Sat.CNF
import ParallelHappyEdge.Flip

open Std.Sat

namespace ParallelHappyEdge

/-! ### Edge indexing in `allEdges n` -/

/-- Exact 0-based lexicographical index of a canonical edge `(u, v)` (`u < v < n`)
    within `allEdges n`. Runs in O(1) inside the Lean kernel. -/
def edgeIdx (n : Nat) (e : Edge) : Nat :=
  e.1 * (2 * n - 1 - e.1) / 2 + (e.2 - e.1 - 1)

/-- Number of edges with first endpoint `< k` in `allEdges n`. -/
private def edgePrefixLen (n k : Nat) : Nat :=
  k * (2 * n - 1 - k) / 2

private theorem edgePrefixLen_zero (n : Nat) : edgePrefixLen n 0 = 0 := by
  simp [edgePrefixLen]

private theorem edgePrefixLen_succ (n k : Nat) (hk : k < n) :
    edgePrefixLen n (k + 1) = edgePrefixLen n k + (n - k - 1) := by
  unfold edgePrefixLen
  have h1 : 2 * n - 1 - k = (2 * n - 1 - (k + 1)) + 1 := by omega
  have h2 : (k + 1) * (2 * n - 1 - (k + 1)) =
            k * (2 * n - 1 - k) + 2 * (n - k - 1) := by
    have : (k + 1) * (2 * n - 1 - (k + 1)) + k =
           k * (2 * n - 1 - (k + 1)) + (2 * n - 1 - (k + 1)) + k := by
      rw [Nat.add_mul, Nat.one_mul]
    have ha : k * (2 * n - 1 - k) = k * (2 * n - 1 - (k + 1)) + k := by
      rw [h1, Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- Generalized helper: index of `(u, v)` inside `(List.range k).flatMap (fun u => ...)`
    equals `edgePrefixLen n u + (v - u - 1)` for `u < k ≤ n` and `u < v < n`. -/
private theorem allEdges_prefix_length (n k : Nat) (hk : k ≤ n) :
    ((List.range k).flatMap fun u =>
      (List.range (n - u - 1)).map fun d => (u, u + 1 + d)).length =
    edgePrefixLen n k := by
  induction k with
  | zero => simp [edgePrefixLen_zero]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_map, List.length_range]
    rw [edgePrefixLen_succ n m (by omega)]

private theorem allEdges_prefix_getElem? (n k : Nat) (hk : k ≤ n)
    {u v : Nat} (hu : u < k) (huv : u < v) (hv : v < n) :
    ((List.range k).flatMap fun u =>
      (List.range (n - u - 1)).map fun d => (u, u + 1 + d))[edgeIdx n (u, v)]? =
    some (u, v) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range m).flatMap fun u =>
      (List.range (n - u - 1)).map fun d => (u, u + 1 + d)).length = edgePrefixLen n m :=
      allEdges_prefix_length n m (by omega)
    by_cases hum : u < m
    · have hlt : edgeIdx n (u, v) < edgePrefixLen n m := by
        have h1 : edgeIdx n (u, v) < edgePrefixLen n (u + 1) := by
          unfold edgeIdx
          rw [edgePrefixLen_succ n u (by omega)]
          unfold edgePrefixLen
          dsimp only
          omega
        have hmono : ∀ a b, a ≤ b → b ≤ n → edgePrefixLen n a ≤ edgePrefixLen n b := by
          intro a b hab hbn
          induction b with
          | zero => have h0 : a = 0 := by omega
                    rw [h0]; exact Nat.le_refl _
          | succ b' ihb =>
            by_cases hab' : a ≤ b'
            · have := ihb hab' (by omega)
              rw [edgePrefixLen_succ n b' (by omega)]
              omega
            · have heq' : a = b' + 1 := by omega
              rw [heq']; exact Nat.le_refl _
        exact Nat.lt_of_lt_of_le h1 (hmono (u + 1) m (by omega) (by omega))
      rw [List.getElem?_append_left (by omega)]
      exact ih (by omega) hum
    · have heq : u = m := by omega
      subst heq
      have hge : edgePrefixLen n u ≤ edgeIdx n (u, v) := by
        unfold edgeIdx edgePrefixLen; dsimp only; omega
      rw [List.getElem?_append_right (by omega)]
      rw [hlen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hsub : edgeIdx n (u, v) - edgePrefixLen n u = v - u - 1 := by
        unfold edgeIdx edgePrefixLen; dsimp only; omega
      rw [hsub, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      omega

/-- Fundamental bijection lemma: for every valid edge `e` (`e.1 < e.2 < n`),
    `(allEdges n)[edgeIdx n e]? = some e`. -/
theorem allEdges_getElem?_edgeIdx (n : Nat) {e : Edge} (he : ValidEdge n e) :
    (allEdges n)[edgeIdx n e]? = some e := by
  cases e with
  | mk u v =>
    exact allEdges_prefix_getElem? n n (Nat.le_refl n) (Nat.lt_trans he.1 he.2) he.1 he.2

theorem edgeIdx_lt_allEdges (n : Nat) {e : Edge} (he : ValidEdge n e) :
    edgeIdx n e < (allEdges n).length := by
  have h := allEdges_getElem?_edgeIdx n he
  by_cases hlt : edgeIdx n e < (allEdges n).length
  · exact hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    cases h

theorem allEdges_getElem_edgeIdx (n : Nat) {e : Edge} (he : ValidEdge n e) :
    (allEdges n)[edgeIdx n e]'(edgeIdx_lt_allEdges n he) = e := by
  have h := allEdges_getElem?_edgeIdx n he
  rw [List.getElem?_eq_getElem (edgeIdx_lt_allEdges n he)] at h
  exact Option.some.inj h

/-! ### Minimal Certification CNF Builder (100% Kernel-Reducible, List-based) -/

/-- 0-based `Std.Sat.CNF Nat` edge variable (`dimacs = 1 + i * M + eIdx`). -/
def edgeVar (M i eIdx : Nat) : Nat := i * M + eIdx

/-- 0-based `Std.Sat.CNF Nat` flip variable (`dimacs = 1 + (ℓ + 1) * M + i * K + flIdx`). -/
def flipVar (M K ℓ i flIdx : Nat) : Nat := (ℓ + 1) * M + i * K + flIdx

/-- Build the exact ordered list of clauses of `CNF_happy_cert(S, T₀, T₁, ℓ)`.
    Matches `rust-hunter/src/cnf.rs` (`export-cert`) clause-for-clause and literal-for-literal. -/
def certClauses (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat) : List (CNF.Clause Nat) :=
  let n := S.n
  let edges := allEdges n
  let M := edges.length
  let flips := allFlips S
  let K := flips.length
  let edgesIdx := edges.zipIdx
  let flipsIdx := flips.zipIdx
  let ev (i eIdx : Nat) : Nat := edgeVar M i eIdx
  let fv (i flIdx : Nat) : Nat := flipVar M K ℓ i flIdx
  -- C1a: initial state T₀ at step 0
  let c1a : List (CNF.Clause Nat) :=
    edgesIdx.map fun (e, eIdx) => [(ev 0 eIdx, T₀.edges.contains e)]
  -- C1b: target state T₁ at step ℓ
  let c1b : List (CNF.Clause Nat) :=
    edgesIdx.map fun (e, eIdx) => [(ev ℓ eIdx, T₁.edges.contains e)]
  -- C2, C3, C4: grouped per (i, fl)
  let c234 : List (CNF.Clause Nat) :=
    (List.range ℓ).flatMap fun i =>
      flipsIdx.flatMap fun (q, flIdx) =>
        let fLit : Literal Nat := (fv i flIdx, false)
        let bIdxs := q.boundary.map (edgeIdx n)
        let oldIdx := edgeIdx n q.oldDiag
        let newIdx := edgeIdx n q.newDiag
        let c2 := [fLit, (ev i oldIdx, true)] ::
                  bIdxs.map fun bIdx => [fLit, (ev i bIdx, true)]
        let c3 := [fLit, (ev (i + 1) newIdx, true)] ::
                  bIdxs.map fun bIdx => [fLit, (ev (i + 1) bIdx, true)]
        let c4 := [[fLit, (ev (i + 1) oldIdx, false)]]
        c2 ++ c3 ++ c4
  -- C5: interleaved (C5a disappearing, C5b appearing) per (i, e)
  let c5 : List (CNF.Clause Nat) :=
    (List.range ℓ).flatMap fun i =>
      edgesIdx.flatMap fun (e, eIdx) =>
        let flOld := flipsIdx.filterMap fun (q, flIdx) =>
          if q.oldDiag == e then some (fv i flIdx, true) else none
        let flNew := flipsIdx.filterMap fun (q, flIdx) =>
          if q.newDiag == e then some (fv i flIdx, true) else none
        let c5a : CNF.Clause Nat := (ev i eIdx, false) :: (ev (i + 1) eIdx, true) :: flOld
        let c5b : CNF.Clause Nat := (ev i eIdx, true) :: (ev (i + 1) eIdx, false) :: flNew
        [c5a, c5b]
  -- H1: happy edges locked True at all steps 0..=ℓ
  let h1 : List (CNF.Clause Nat) :=
    (List.range (ℓ + 1)).flatMap fun i =>
      edgesIdx.filterMap fun (e, eIdx) =>
        if T₀.edges.contains e && T₁.edges.contains e then
          some [(ev i eIdx, true)]
        else
          none
  -- H2: edges strictly crossing any happy edge locked False at all steps 0..=ℓ
  let h2 : List (CNF.Clause Nat) :=
    (List.range (ℓ + 1)).flatMap fun i =>
      edgesIdx.filterMap fun (e, eIdx) =>
        if edges.any (fun h => T₀.edges.contains h && T₁.edges.contains h && edgesCross S e h) then
          some [(ev i eIdx, false)]
        else
          none
  c1a ++ c1b ++ c234 ++ c5 ++ h1 ++ h2

/-- Minimal certification CNF formula `CNF_happy_cert(S, T₀, T₁, ℓ)` as a `Std.Sat.CNF Nat`. -/
def certCNF (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat) : CNF Nat :=
  { clauses := (certClauses S T₀ T₁ ℓ).toArray }

/-! ### Induced Truth Assignment from a Length-`ℓ` Parallel Flip Path -/

/-- Truth assignment induced by a length-`ℓ` parallel flip path `p`. -/
def pathVal {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (p : ParallelFlipPath S T₀ T₁ ℓ) (v : Nat) : Bool :=
  let edges := allEdges S.n
  let M := edges.length
  let flips := allFlips S
  let K := flips.length
  if v < (ℓ + 1) * M then
    let i := v / M
    let eIdx := v % M
    match p.states[i]?, edges[eIdx]? with
    | some Ti, some e => Ti.edges.contains e
    | _, _ => false
  else
    let w := v - (ℓ + 1) * M
    let i := w / K
    let flIdx := w % K
    match p.flips[i]?, flips[flIdx]? with
    | some Fi, some q => Fi.contains q
    | _, _ => false

theorem pathVal_edgeVar {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (p : ParallelFlipPath S T₀ T₁ ℓ)
    {i eIdx : Nat} (hi : i ≤ ℓ) (he : eIdx < (allEdges S.n).length) :
    pathVal p (edgeVar (allEdges S.n).length i eIdx) =
      (p.states[i]'(by have := p.states_len; omega)).edges.contains ((allEdges S.n)[eIdx]'he) := by
  unfold pathVal edgeVar
  dsimp only
  let M := (allEdges S.n).length
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) he
  have hlt : i * M + eIdx < (ℓ + 1) * M := by
    have h1 : i * M + eIdx < i * M + M := Nat.add_lt_add_left he _
    have h2 : i * M + M = (i + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (i + 1) * M ≤ (ℓ + 1) * M := Nat.mul_le_mul_right M (Nat.add_le_add_right hi 1)
    omega
  simp only [show i * (allEdges S.n).length + eIdx < (ℓ + 1) * (allEdges S.n).length from hlt, ↓reduceIte]
  have hdiv : (i * M + eIdx) / M = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt he, Nat.zero_add]
  have hmod : (i * M + eIdx) % M = eIdx := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  rw [show (i * (allEdges S.n).length + eIdx) / (allEdges S.n).length = i from hdiv,
      show (i * (allEdges S.n).length + eIdx) % (allEdges S.n).length = eIdx from hmod]
  have his : i < p.states.length := by have := p.states_len; omega
  simp [List.getElem?_eq_getElem his, List.getElem?_eq_getElem he]

theorem pathVal_edgeVar_edgeIdx {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (p : ParallelFlipPath S T₀ T₁ ℓ)
    {i : Nat} (hi : i ≤ ℓ) {e : Edge} (he : ValidEdge S.n e) :
    pathVal p (edgeVar (allEdges S.n).length i (edgeIdx S.n e)) =
      (p.states[i]'(by have := p.states_len; omega)).edges.contains e := by
  rw [pathVal_edgeVar p hi (edgeIdx_lt_allEdges S.n he), allEdges_getElem_edgeIdx S.n he]

theorem pathVal_flipVar {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (p : ParallelFlipPath S T₀ T₁ ℓ)
    {i flIdx : Nat} (hi : i < ℓ) (hfl : flIdx < (allFlips S).length) :
    pathVal p (flipVar (allEdges S.n).length (allFlips S).length ℓ i flIdx) =
      (p.flips[i]'(by have := p.flips_len; omega)).contains ((allFlips S)[flIdx]'hfl) := by
  unfold pathVal flipVar
  dsimp only
  let M := (allEdges S.n).length
  let K := (allFlips S).length
  have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) hfl
  have hnotlt : ¬ ((ℓ + 1) * M + i * K + flIdx < (ℓ + 1) * M) := by omega
  simp only [show ¬ ((ℓ + 1) * (allEdges S.n).length + i * (allFlips S).length + flIdx <
                     (ℓ + 1) * (allEdges S.n).length) from hnotlt, ↓reduceIte]
  have hsub : (ℓ + 1) * M + i * K + flIdx - (ℓ + 1) * M = i * K + flIdx := by omega
  rw [show (ℓ + 1) * (allEdges S.n).length + i * (allFlips S).length + flIdx -
           (ℓ + 1) * (allEdges S.n).length = i * K + flIdx from hsub]
  have hdiv : (i * K + flIdx) / K = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt hfl, Nat.zero_add]
  have hmod : (i * K + flIdx) % K = flIdx := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfl]
  rw [show (i * K + flIdx) / (allFlips S).length = i from hdiv,
      show (i * K + flIdx) % (allFlips S).length = flIdx from hmod]
  have hif : i < p.flips.length := by have := p.flips_len; omega
  simp [List.getElem?_eq_getElem hif, List.getElem?_eq_getElem hfl]

/-! ### Helper for `List.zipIdx` membership -/

private theorem mem_zipIdx_iff {α : Type} {l : List α} {x : α} {idx : Nat} :
    (x, idx) ∈ l.zipIdx → ∃ (h : idx < l.length), l[idx] = x := by
  intro hmem
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
  simp only [List.length_zipIdx] at hk
  have hkget := List.getElem_zipIdx (l := l) (i := k) (j := 0) (by simp [hk])
  rw [hkget] at hkeq
  have hp := Prod.mk.inj hkeq
  have hke : k = idx := by omega
  subst hke
  exact ⟨hk, hp.1⟩

/-! ### Clause-by-Clause Soundness Proof -/

/-- Every clause of `certCNF S T₀ T₁ ℓ` evaluates to `true` under `pathVal p`
    for any length-`ℓ` happy-preserving parallel flip path `p`. -/
theorem certClauses_sat {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (p : ParallelFlipPath S T₀ T₁ ℓ)
    (hp : HappyPreservingParallelPath S T₀ T₁ ℓ p)
    (cl : CNF.Clause Nat) (hcl : cl ∈ certClauses S T₀ T₁ ℓ) :
    CNF.Clause.eval (pathVal p) cl = true := by
  unfold certClauses at hcl
  dsimp only at hcl
  -- Unpack the 6 clause groups: c1a ++ c1b ++ c234 ++ c5 ++ h1 ++ h2
  simp only [List.mem_append] at hcl
  rcases hcl with ((((hcl | hcl) | hcl) | hcl) | hcl) | hcl
  · -- Group 1a: initial state T₀ at step 0
    obtain ⟨⟨e, eIdx⟩, hmem, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨helt, hget⟩ := mem_zipIdx_iff hmem
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    rw [pathVal_edgeVar p (Nat.zero_le ℓ) helt, hget, p.start_eq]
    exact beq_self_eq_true _
  · -- Group 1b: target state T₁ at step ℓ
    obtain ⟨⟨e, eIdx⟩, hmem, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨helt, hget⟩ := mem_zipIdx_iff hmem
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
    rw [pathVal_edgeVar p (Nat.le_refl ℓ) helt, hget, p.end_eq]
    exact beq_self_eq_true _
  · -- Group 2, 3, 4: flip preconditions, postconditions, old-diagonal removal
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨i, hi, ⟨q, flIdx⟩, hqmem, hcl⟩ := hcl
    obtain ⟨hflt, hqget⟩ := mem_zipIdx_iff hqmem
    have hq_in_all : q ∈ allFlips S := by rw [← hqget]; exact List.getElem_mem hflt
    have hq_empty : isEmptyConvexQuad S q = true := (mem_allFlips_iff S q).mp hq_in_all
    have hfq := emptyQuadFacts_of_isEmptyConvexQuad hq_empty
    have hvalid_old : ValidEdge S.n q.oldDiag := ⟨hfq.u_lt_v, hfq.v_lt_n⟩
    have hvalid_new : ValidEdge S.n q.newDiag := ⟨hfq.u2_lt_v2, hfq.v2_lt_n⟩
    have hvalid_b : ∀ b ∈ q.boundary, ValidEdge S.n b := by
      intro b hb
      simp only [Flip.boundary, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact canonEdge_valid (Nat.lt_trans hfq.u_lt_v hfq.v_lt_n) (Nat.lt_trans hfq.u2_lt_v2 hfq.v2_lt_n) hfq.u_ne_u2
      · exact canonEdge_valid (Nat.lt_trans hfq.u_lt_v hfq.v_lt_n) hfq.v2_lt_n hfq.u_ne_v2
      · exact canonEdge_valid hfq.v_lt_n (Nat.lt_trans hfq.u2_lt_v2 hfq.v2_lt_n) hfq.v_ne_u2
      · exact canonEdge_valid hfq.v_lt_n hfq.v2_lt_n hfq.v_ne_v2
    have hstep := p.steps_valid i hi
    have hval_f : pathVal p (flipVar (allEdges S.n).length (allFlips S).length ℓ i flIdx) =
        (p.flips[i]'(by have := p.flips_len; omega)).contains q := by
      rw [pathVal_flipVar p hi hflt, hqget]
    -- Case split on whether q ∈ p.flips[i]
    by_cases hqin : q ∈ p.flips[i]'(by have := p.flips_len; omega)
    · -- q is executed at step i! Verify each of C2, C3, C4
      have hq_unit := hstep.1 q hqin
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcl
      rcases hcl with ((rfl | ⟨bIdx, ⟨b, hb, rfl⟩, rfl⟩) | (rfl | ⟨bIdx, ⟨b, hb, rfl⟩, rfl⟩)) | rfl
      · -- C2 oldDiag
        simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        right
        rw [pathVal_edgeVar_edgeIdx p (Nat.le_of_lt hi) hvalid_old]
        simp [hq_unit.2.1]
      · -- C2 boundary edge b
        simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        right
        rw [pathVal_edgeVar_edgeIdx p (Nat.le_of_lt hi) (hvalid_b b hb)]
        simp [hq_unit.2.2 b hb]
      · -- C3 newDiag
        simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        right
        rw [pathVal_edgeVar_edgeIdx p (by omega) hvalid_new]
        have hnew_in : q.newDiag ∈ (p.states[i + 1]'(by have := p.states_len; omega)).edges :=
          (hstep.2.2 q.newDiag).mpr (Or.inr ⟨q, hqin, rfl⟩)
        simp [hnew_in]
      · -- C3 boundary edge b preserved in T_{i+1}
        simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        right
        rw [pathVal_edgeVar_edgeIdx p (by omega) (hvalid_b b hb)]
        have hb_next := hstep.boundary_in_next hqin hb
        simp [hb_next]
      · -- C4 oldDiag removed from T_{i+1}
        simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        right
        rw [pathVal_edgeVar_edgeIdx p (by omega) hvalid_old]
        have hnot_in := hstep.oldDiag_not_in_next hqin
        cases hc : (p.states[i + 1]'(by have := p.states_len; omega)).edges.contains q.oldDiag
        · rfl
        · exact absurd ((list_contains_iff _ _).mp hc) hnot_in
    · -- q is NOT executed at step i: the leading literal `¬f(i, flIdx)` satisfies EVERY clause!
      have hf_false : pathVal p (flipVar (allEdges S.n).length (allFlips S).length ℓ i flIdx) = false := by
        rw [hval_f]
        cases hc : (p.flips[i]'(by have := p.flips_len; omega)).contains q
        · rfl
        · exact absurd ((list_contains_iff _ _).mp hc) hqin
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcl
      rcases hcl with ((rfl | ⟨bIdx, _, rfl⟩) | (rfl | ⟨bIdx, _, rfl⟩)) | rfl <;>
        simp [CNF.Clause.eval, hf_false]
  · -- Group 5: edge frame axioms (both C5a disappearing and C5b appearing)
    simp only [List.mem_flatMap, List.mem_range] at hcl
    obtain ⟨i, hi, ⟨e, eIdx⟩, hemem, hcl⟩ := hcl
    obtain ⟨helt, heget⟩ := mem_zipIdx_iff hemem
    have hstep := p.steps_valid i hi
    have hve_i : pathVal p (edgeVar (allEdges S.n).length i eIdx) =
        (p.states[i]'(by have := p.states_len; omega)).edges.contains e := by
      rw [pathVal_edgeVar p (Nat.le_of_lt hi) helt, heget]
    have hve_next : pathVal p (edgeVar (allEdges S.n).length (i + 1) eIdx) =
        (p.states[i + 1]'(by have := p.states_len; omega)).edges.contains e := by
      rw [pathVal_edgeVar p (by omega) helt, heget]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · -- C5a: edge disappears (e ∈ T_i ∧ e ∉ T_{i+1}) -> some flip q ∈ F_i has oldDiag = e
      simp only [CNF.Clause.eval, List.any_cons, Bool.or_eq_true, hve_i, hve_next]
      cases h1 : (p.states[i]'(by have := p.states_len; omega)).edges.contains e
      · left; rfl
      · cases h2 : (p.states[i + 1]'(by have := p.states_len; omega)).edges.contains e
        · right; right
          have hin_i : e ∈ (p.states[i]'(by have := p.states_len; omega)).edges :=
            (list_contains_iff _ _).mp h1
          have hnot_next : e ∉ (p.states[i + 1]'(by have := p.states_len; omega)).edges := by
            intro hmem
            have := (list_contains_iff _ _).mpr hmem
            rw [h2] at this; cases this
          -- By transition formula, some q ∈ F_i must have q.oldDiag = e
          have hex : ∃ q ∈ p.flips[i]'(by have := p.flips_len; omega), q.oldDiag = e := by
            apply Classical.byContradiction
            intro hno
            have hkeep : e ∈ (p.states[i + 1]'(by have := p.states_len; omega)).edges :=
              (hstep.2.2 e).mpr (Or.inl ⟨hin_i, fun q hq heq => hno ⟨q, hq, heq⟩⟩)
            exact hnot_next hkeep
          obtain ⟨q, hq_in_Fi, hq_old⟩ := hex
          have hq_in_all : q ∈ allFlips S := (mem_allFlips_iff S q).mpr (hstep.1 q hq_in_Fi).1
          obtain ⟨flIdx, hflt, hflget⟩ := List.getElem_of_mem hq_in_all
          have hzip_mem : (q, flIdx) ∈ (allFlips S).zipIdx := by
            have hlen_z : flIdx < (allFlips S).zipIdx.length := by simp [hflt]
            have hzget := List.getElem_zipIdx (l := allFlips S) (i := flIdx) (j := 0) hlen_z
            have : (allFlips S).zipIdx[flIdx]'hlen_z = (q, flIdx) := by
              rw [hzget, hflget]; simp
            rw [← this]
            exact List.getElem_mem hlen_z
          rw [List.any_eq_true]
          refine ⟨(flipVar (allEdges S.n).length (allFlips S).length ℓ i flIdx, true), ?_, ?_⟩
          · rw [List.mem_filterMap]
            exact ⟨(q, flIdx), hzip_mem, by simp [hq_old]⟩
          · rw [pathVal_flipVar p hi hflt, hflget]
            simp [hq_in_Fi]
        · right; left; rfl
    · -- C5b: edge appears (e ∉ T_i ∧ e ∈ T_{i+1}) -> some flip q ∈ F_i has newDiag = e
      simp only [CNF.Clause.eval, List.any_cons, Bool.or_eq_true, hve_i, hve_next]
      cases h1 : (p.states[i]'(by have := p.states_len; omega)).edges.contains e
      · cases h2 : (p.states[i + 1]'(by have := p.states_len; omega)).edges.contains e
        · right; left; rfl
        · right; right
          have hnot_i : e ∉ (p.states[i]'(by have := p.states_len; omega)).edges := by
            intro hmem
            have := (list_contains_iff _ _).mpr hmem
            rw [h1] at this; cases this
          have hin_next : e ∈ (p.states[i + 1]'(by have := p.states_len; omega)).edges :=
            (list_contains_iff _ _).mp h2
          -- By transition formula, some q ∈ F_i must have q.newDiag = e
          have htrans := (hstep.2.2 e).mp hin_next
          rcases htrans with ⟨hin_i, _⟩ | ⟨q, hq_in_Fi, hq_new⟩
          · exact absurd hin_i hnot_i
          · have hq_in_all : q ∈ allFlips S := (mem_allFlips_iff S q).mpr (hstep.1 q hq_in_Fi).1
            obtain ⟨flIdx, hflt, hflget⟩ := List.getElem_of_mem hq_in_all
            have hzip_mem : (q, flIdx) ∈ (allFlips S).zipIdx := by
              have hlen_z : flIdx < (allFlips S).zipIdx.length := by simp [hflt]
              have hzget := List.getElem_zipIdx (l := allFlips S) (i := flIdx) (j := 0) hlen_z
              have : (allFlips S).zipIdx[flIdx]'hlen_z = (q, flIdx) := by
                rw [hzget, hflget]; simp
              rw [← this]
              exact List.getElem_mem hlen_z
            rw [List.any_eq_true]
            refine ⟨(flipVar (allEdges S.n).length (allFlips S).length ℓ i flIdx, true), ?_, ?_⟩
            · rw [List.mem_filterMap]
              exact ⟨(q, flIdx), hzip_mem, by simp [hq_new]⟩
            · rw [pathVal_flipVar p hi hflt, hflget]
              simp [hq_in_Fi]
      · left; rfl
  · -- Group H1: happy edge unit clauses
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hcl
    obtain ⟨i, hi, ⟨e, eIdx⟩, hemem, hif⟩ := hcl
    obtain ⟨helt, heget⟩ := mem_zipIdx_iff hemem
    split at hif
    · rename_i hhappy
      cases hif
      simp only [Bool.and_eq_true, list_contains_iff] at hhappy
      have h_in_Ti : e ∈ (p.states[i]'(by have := p.states_len; omega)).edges :=
        hp e hhappy i (by have := p.states_len; omega)
      simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
      rw [pathVal_edgeVar p (by omega) helt, heget]
      simp [h_in_Ti]
    · cases hif
  · -- Group H2: edges strictly crossing any happy edge forbidden at all steps (2-line planarity lemma)
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hcl
    obtain ⟨i, hi, ⟨e, eIdx⟩, hemem, hif⟩ := hcl
    obtain ⟨helt, heget⟩ := mem_zipIdx_iff hemem
    split at hif
    · rename_i hcross_any
      cases hif
      simp only [List.any_eq_true, Bool.and_eq_true, list_contains_iff] at hcross_any
      obtain ⟨h, _h_all, ⟨hh0, hh1⟩, hcross⟩ := hcross_any
      have hh_in_Ti : h ∈ (p.states[i]'(by have := p.states_len; omega)).edges :=
        hp h ⟨hh0, hh1⟩ i (by have := p.states_len; omega)
      simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
      rw [pathVal_edgeVar p (by omega) helt, heget]
      cases hc : (p.states[i]'(by have := p.states_len; omega)).edges.contains e
      · rfl
      · have he_in_Ti : e ∈ (p.states[i]'(by have := p.states_len; omega)).edges :=
          (list_contains_iff _ _).mp hc
        have hnc := (p.states[i]'(by have := p.states_len; omega)).non_crossing e he_in_Ti h hh_in_Ti
        rw [hcross] at hnc
        cases hnc
    · cases hif

/-! ### Main One-Way Soundness Theorem -/

/-- One-way soundness for exact length `ℓ`:
    if `certCNF S T₀ T₁ ℓ` is UNSAT, then no happy-preserving parallel flip path of
    length `ℓ` exists between `T₀` and `T₁`. -/
theorem no_happy_path_exact_of_unsat {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (hunsat : (certCNF S T₀ T₁ ℓ).Unsat) :
    ¬ ∃ p : ParallelFlipPath S T₀ T₁ ℓ, HappyPreservingParallelPath S T₀ T₁ ℓ p := by
  rintro ⟨p, hp⟩
  have heval := hunsat (pathVal p)
  rw [CNF.eval, Array.all_eq_false'] at heval
  obtain ⟨cl, hcl, hfalse⟩ := heval
  simp only [certCNF, List.mem_toArray] at hcl
  exact hfalse (certClauses_sat p hp cl hcl)

/-- Main Lower-Bound Certification Theorem (combining padding + SAT soundness):
    If `certCNF S T₀ T₁ ℓ` is UNSAT, then for ALL `k ≤ ℓ`, NO happy-preserving
    parallel flip path of length `k` exists between `T₀` and `T₁`. -/
theorem no_happy_path_le_of_unsat {S : PointSet} {T₀ T₁ : Triangulation S} {ℓ : Nat}
    (hunsat : (certCNF S T₀ T₁ ℓ).Unsat) :
    ∀ k ≤ ℓ, ¬ ∃ p : ParallelFlipPath S T₀ T₁ k, HappyPreservingParallelPath S T₀ T₁ k p := by
  intro k hkle ⟨p, hp⟩
  obtain ⟨p', hp'⟩ := hp.pad hkle p
  exact no_happy_path_exact_of_unsat hunsat ⟨p', hp'⟩

end ParallelHappyEdge
