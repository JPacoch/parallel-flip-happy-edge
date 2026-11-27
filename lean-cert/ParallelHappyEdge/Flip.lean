/-
  ParallelHappyEdge/Flip.lean

  Formal definitions of:
  - Valid unit flip in a triangulation
  - Valid parallel flip (allowing the no-op empty flip set `F = []`)
  - Valid parallel flip path of length `ℓ`
  - Happy edges and happy-preserving parallel flip paths
  - Padding lemma: any happy-preserving path of length `k ≤ ℓ` pads to length `ℓ`
  - Key structural lemmas needed for SAT soundness (boundary preservation & old-diagonal removal)
-/

import ParallelHappyEdge.Geom

namespace ParallelHappyEdge

/-- A single directed flip `q` is valid in triangulation `T` iff `q` is an empty
    strictly convex quadrilateral of `S` whose old diagonal and all 4 boundary edges
    belong to `T`. -/
def ValidUnitFlip (S : PointSet) (T : Triangulation S) (q : Flip) : Prop :=
  isEmptyConvexQuad S q = true ∧
  q.oldDiag ∈ T.edges ∧
  ∀ b ∈ q.boundary, b ∈ T.edges

/-- A list `F` of flips is pairwise triangle-disjoint (which also forbids duplicates). -/
def PairwiseTriDisjoint (F : List Flip) : Prop :=
  ∀ (i j : Nat) (hi : i < F.length) (hj : j < F.length),
    i < j → flipsShareTriangle F[i] F[j] = false

/-- A parallel flip `F` transforms `T` into `T'` iff:
    1. Every `q ∈ F` is a valid unit flip in `T`.
    2. Flips in `F` are pairwise triangle-disjoint (empty `F = []` is allowed as a no-op!).
    3. `T'` consists precisely of edges kept from `T` (not an old diagonal of any `q ∈ F`)
       together with the new diagonals of all `q ∈ F`. -/
def ValidParallelFlip (S : PointSet) (T : Triangulation S) (F : List Flip) (T' : Triangulation S) : Prop :=
  (∀ q ∈ F, ValidUnitFlip S T q) ∧
  PairwiseTriDisjoint F ∧
  ∀ e : Edge, e ∈ T'.edges ↔
    (e ∈ T.edges ∧ ∀ q ∈ F, q.oldDiag ≠ e) ∨ (∃ q ∈ F, q.newDiag = e)

/-- The no-op parallel flip (`F = []`) is always valid from `T` to `T`. -/
theorem validParallelFlip_noop (S : PointSet) (T : Triangulation S) :
    ValidParallelFlip S T [] T := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq; cases hq
  · intro i j hi; simp at hi
  · intro e; simp

/-- A parallel flip path of length `ℓ` from `T₀` to `T₁` is a sequence of `ℓ + 1`
    triangulations `states[0], ..., states[ℓ]` and `ℓ` parallel flip sets
    `flips[0], ..., flips[ℓ - 1]`. -/
structure ParallelFlipPath (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat) where
  states : List (Triangulation S)
  flips : List (List Flip)
  states_len : states.length = ℓ + 1
  flips_len : flips.length = ℓ
  start_eq : states[0]'(by omega) = T₀
  end_eq : states[ℓ]'(by omega) = T₁
  steps_valid : ∀ (i : Nat) (hi : i < ℓ),
    ValidParallelFlip S (states[i]'(by omega)) (flips[i]'(by omega)) (states[i + 1]'(by omega))

/-- There exists a valid parallel flip path of length `ℓ` from `T₀` to `T₁`. -/
def ValidParallelPath (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat) : Prop :=
  Nonempty (ParallelFlipPath S T₀ T₁ ℓ)

/-- An edge is happy for `(T₀, T₁)` iff it belongs to both `T₀` and `T₁`. -/
def IsHappyEdge {S : PointSet} (T₀ T₁ : Triangulation S) (e : Edge) : Prop :=
  e ∈ T₀.edges ∧ e ∈ T₁.edges

/-- A parallel flip path `p` of length `k` from `T₀` to `T₁` is happy-preserving iff
    every happy edge `h ∈ T₀ ∩ T₁` belongs to every intermediate triangulation `p.states[i]`. -/
def HappyPreservingParallelPath (S : PointSet) (T₀ T₁ : Triangulation S) (k : Nat)
    (p : ParallelFlipPath S T₀ T₁ k) : Prop :=
  ∀ e : Edge, IsHappyEdge T₀ T₁ e →
    ∀ (i : Nat) (hi : i < p.states.length), e ∈ p.states[i].edges

/-! ### Padding Lemma (No-Op Suffix Padding) -/

/-- Pad a parallel flip path of length `k` by one no-op step to length `k + 1`. -/
def ParallelFlipPath.padOne {S : PointSet} {T₀ T₁ : Triangulation S} {k : Nat}
    (p : ParallelFlipPath S T₀ T₁ k) : ParallelFlipPath S T₀ T₁ (k + 1) where
  states := p.states ++ [T₁]
  flips := p.flips ++ [[]]
  states_len := by simp [p.states_len]
  flips_len := by simp [p.flips_len]
  start_eq := by
    have hlen := p.states_len
    have h0 : 0 < p.states.length := by omega
    rw [List.getElem_append_left h0]
    exact p.start_eq
  end_eq := by
    have hlen : p.states.length = k + 1 := p.states_len
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  steps_valid := by
    intro i hi
    have hlen : p.states.length = k + 1 := p.states_len
    have hflen : p.flips.length = k := p.flips_len
    by_cases hik : i < k
    · have hi1 : i < p.states.length := by omega
      have hi2 : i < p.flips.length := by omega
      have hi3 : i + 1 < p.states.length := by omega
      rw [List.getElem_append_left hi1, List.getElem_append_left hi2, List.getElem_append_left hi3]
      exact p.steps_valid i hik
    · have heq : i = k := by omega
      rcases heq with rfl
      have hi1 : i < p.states.length := by omega
      rw [List.getElem_append_left hi1]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, hflen, Nat.sub_self, List.getElem_cons_zero]
      rw [p.end_eq]
      exact validParallelFlip_noop S T₁

theorem HappyPreservingParallelPath.padOne {S : PointSet} {T₀ T₁ : Triangulation S} {k : Nat}
    {p : ParallelFlipPath S T₀ T₁ k}
    (hp : HappyPreservingParallelPath S T₀ T₁ k p) :
    HappyPreservingParallelPath S T₀ T₁ (k + 1) p.padOne := by
  intro e he i hi
  dsimp [ParallelFlipPath.padOne] at hi ⊢
  by_cases hlt : i < p.states.length
  · rw [List.getElem_append_left hlt]
    exact hp e he i hlt
  · rw [List.getElem_append_right (by omega)]
    have hlen : p.states.length = k + 1 := p.states_len
    have : i - p.states.length = 0 := by simp [List.length_append, hlen] at hi; omega
    simp [this, he.2]

/-- Padding lemma: any happy-preserving parallel flip path of length `k ≤ ℓ` can be
    padded with no-op steps to a happy-preserving parallel flip path of length `ℓ`. -/
theorem HappyPreservingParallelPath.pad {S : PointSet} {T₀ T₁ : Triangulation S} {k ℓ : Nat}
    (hkle : k ≤ ℓ) (p : ParallelFlipPath S T₀ T₁ k)
    (hp : HappyPreservingParallelPath S T₀ T₁ k p) :
    ∃ p' : ParallelFlipPath S T₀ T₁ ℓ, HappyPreservingParallelPath S T₀ T₁ ℓ p' := by
  induction ℓ with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact ⟨p, hp⟩
  | succ m ih =>
    by_cases hkm : k ≤ m
    · obtain ⟨pm, hpm⟩ := ih hkm
      exact ⟨pm.padOne, hpm.padOne⟩
    · have hk : k = m + 1 := by omega
      subst hk
      exact ⟨p, hp⟩

/-! ### Structural Lemmas for SAT Soundness -/

/-- No valid flip `q' ∈ F` can create the old diagonal of another flip `q ∈ F`,
    because `oldDiag q'` and `newDiag q'` strictly cross, while both `oldDiag q` and
    `oldDiag q'` belong to the planar triangulation `T`. -/
theorem ValidParallelFlip.oldDiag_not_in_next {S : PointSet} {T T' : Triangulation S}
    {F : List Flip} (hstep : ValidParallelFlip S T F T')
    {q : Flip} (hq : q ∈ F) : q.oldDiag ∉ T'.edges := by
  intro hin
  have htrans := (hstep.2.2 q.oldDiag).mp hin
  rcases htrans with ⟨_, hnot_old⟩ | ⟨q', hq', hnew_eq⟩
  · exact hnot_old q hq rfl
  · have hq_val := hstep.1 q hq
    have hq'_val := hstep.1 q' hq'
    have hfq' := emptyQuadFacts_of_isEmptyConvexQuad hq'_val.1
    have hcross : edgesCross S q'.oldDiag q.oldDiag = true := by
      rw [← hnew_eq]
      exact hfq'.diags_cross
    have hnc := T.non_crossing q'.oldDiag hq'_val.2.1 q.oldDiag hq_val.2.1
    rw [hcross] at hnc
    cases hnc

/-- Core geometric helper: if `q` and `q'` are valid unit flips in `T`, and one of the
    4 boundary edges of `q` equals `q'.oldDiag`, then `q` and `q'` MUST share a triangle! -/
theorem boundary_eq_oldDiag_shares_triangle {S : PointSet} {T : Triangulation S}
    {q q' : Flip}
    (hq : ValidUnitFlip S T q) (hq' : ValidUnitFlip S T q')
    {b : Edge} (hb : b ∈ q.boundary) (heq : q'.oldDiag = b) :
    flipsShareTriangle q q' = true := by
  have hfq := emptyQuadFacts_of_isEmptyConvexQuad hq.1
  have hfq' := emptyQuadFacts_of_isEmptyConvexQuad hq'.1
  have hte_q := hfq.tri_empty_of_any
  have hte_q' := hfq'.tri_empty_of_any
  -- Helper: given an empty triangle `(a, b1, c)` of `q` with `canonEdge a b1 = q'.oldDiag`,
  -- match the apex `c` against `q'.u2` or `q'.v2` depending on which lies on the same side of `q'.oldDiag`.
  have match_apex : ∀ (a b1 c : Nat),
      a < S.n → b1 < S.n → c < S.n →
      a ≠ b1 → a ≠ c → b1 ≠ c →
      canonEdge a b1 = q'.oldDiag →
      canonEdge a c ∈ T.edges → canonEdge b1 c ∈ T.edges →
      (∀ w < S.n, w ≠ a → w ≠ b1 → w ≠ c →
        (orient2d (S.pt a) (S.pt b1) (S.pt c) > 0 →
          pointInTriCCW (S.pt a) (S.pt b1) (S.pt c) (S.pt w) = false) ∧
        (orient2d (S.pt b1) (S.pt a) (S.pt c) > 0 →
          pointInTriCCW (S.pt b1) (S.pt a) (S.pt c) (S.pt w) = false)) →
      (sort3 a b1 c = q'.tri1 ∨ sort3 a b1 c = q'.tri2) := by
    intro a b1 c ha hb1 hc hab hac hbc hcanon he_ac he_bc hemp_c
    -- Since `canonEdge a b1 = (q'.u, q'.v)` and `q'.u < q'.v`, either `(a, b1) = (q'.u, q'.v)` or `(b1, a) = (q'.u, q'.v)`
    have h_ab_cases : (a = q'.u ∧ b1 = q'.v) ∨ (a = q'.v ∧ b1 = q'.u) := by
      unfold canonEdge Flip.oldDiag at hcanon
      split at hcanon
      · left; exact Prod.mk.inj hcanon
      · right; have := Prod.mk.inj hcanon; exact ⟨this.2, this.1⟩
    -- Notice `q'.u2` and `q'.v2` are on strictly opposite sides of `q'.u -> q'.v`
    have hcross' := hfq'.diags_cross
    unfold segmentsCross at hcross'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcross'
    have h_opp' := hcross'.1
    have h_c_ne0 : orient2d (S.pt q'.u) (S.pt q'.v) (S.pt c) ≠ 0 := by
      rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact S.orient2d_ne_zero ha hb1 hc hab hbc hac
      · exact S.orient2d_ne_zero hb1 ha hc (Ne.symm hab) hac hbc
    -- Extract the 4 boundary edges of `q'` in `T`
    have hb_q' := hq'.2.2
    have hq'_uu2 : canonEdge q'.u q'.u2 ∈ T.edges := hb_q' _ (by simp [Flip.boundary])
    have hq'_uv2 : canonEdge q'.u q'.v2 ∈ T.edges := hb_q' _ (by simp [Flip.boundary])
    have hq'_vu2 : canonEdge q'.v q'.u2 ∈ T.edges := hb_q' _ (by simp [Flip.boundary])
    have hq'_vv2 : canonEdge q'.v q'.v2 ∈ T.edges := hb_q' _ (by simp [Flip.boundary])
    -- Normalize `he_ac, he_bc` and `hemp_c` to `(q'.u, q'.v)`
    have h_uc : canonEdge q'.u c ∈ T.edges := by
      rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h_vc : canonEdge q'.v c ∈ T.edges := by
      rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h_qu_ne_c : q'.u ≠ c := by rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h_qv_ne_c : q'.v ≠ c := by rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h_qu_ne_qv : q'.u ≠ q'.v := Nat.ne_of_lt hfq'.u_lt_v
    have hemp_uvc : ∀ w < S.n, w ≠ q'.u → w ≠ q'.v → w ≠ c →
        (orient2d (S.pt q'.u) (S.pt q'.v) (S.pt c) > 0 →
          pointInTriCCW (S.pt q'.u) (S.pt q'.v) (S.pt c) (S.pt w) = false) ∧
        (orient2d (S.pt q'.v) (S.pt q'.u) (S.pt c) > 0 →
          pointInTriCCW (S.pt q'.v) (S.pt q'.u) (S.pt c) (S.pt w) = false) := by
      intro w hw hwu hwv hwc
      rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hemp_c w hw hwu hwv hwc
      · have htmp := hemp_c w hw hwv hwu hwc
        exact ⟨htmp.2, htmp.1⟩
    have hsort : sort3 a b1 c = sort3 q'.u q'.v c := by
      rcases h_ab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact sort3_perm_swap12 q'.u q'.v c
    rw [hsort]
    -- Split on sign of `orient2d (pt q'.u) (pt q'.v) (pt c)` vs `(q'.u2, q'.v2)`
    by_cases hc_pos : orient2d (S.pt q'.u) (S.pt q'.v) (S.pt c) > 0
    · rcases h_opp' with ⟨hu2_pos, _⟩ | ⟨_, hv2_pos⟩
      · left
        have heq_cu2 : c = q'.u2 :=
          triangulation_empty_triangle_unique S T
            (Nat.lt_trans hfq'.u_lt_v hfq'.v_lt_n) hfq'.v_lt_n hc
            (Nat.lt_trans hfq'.u2_lt_v2 hfq'.v2_lt_n)
            h_qu_ne_qv h_qu_ne_c h_qv_ne_c hfq'.u_ne_u2 hfq'.v_ne_u2
            ⟨hc_pos, hu2_pos⟩ h_uc h_vc hq'_uu2 hq'_vu2
            (fun hne => (hemp_uvc q'.u2 (Nat.lt_trans hfq'.u2_lt_v2 hfq'.v2_lt_n)
              (Ne.symm hfq'.u_ne_u2) (Ne.symm hfq'.v_ne_u2) (Ne.symm hne)).1 hc_pos)
            (fun hne => (hte_q'.1 c hc (Ne.symm h_qu_ne_c) (Ne.symm h_qv_ne_c) hne).1 hu2_pos)
        subst heq_cu2; rfl
      · right
        have heq_cv2 : c = q'.v2 :=
          triangulation_empty_triangle_unique S T
            (Nat.lt_trans hfq'.u_lt_v hfq'.v_lt_n) hfq'.v_lt_n hc hfq'.v2_lt_n
            h_qu_ne_qv h_qu_ne_c h_qv_ne_c hfq'.u_ne_v2 hfq'.v_ne_v2
            ⟨hc_pos, hv2_pos⟩ h_uc h_vc hq'_uv2 hq'_vv2
            (fun hne => (hemp_uvc q'.v2 hfq'.v2_lt_n
              (Ne.symm hfq'.u_ne_v2) (Ne.symm hfq'.v_ne_v2) (Ne.symm hne)).1 hc_pos)
            (fun hne => (hte_q'.2 c hc (Ne.symm h_qu_ne_c) (Ne.symm h_qv_ne_c) hne).1 hv2_pos)
        subst heq_cv2; rfl
    · have hc_pos_vu : orient2d (S.pt q'.v) (S.pt q'.u) (S.pt c) > 0 := by
        rw [orient2d_swap_ab]; omega
      rcases h_opp' with ⟨_, hv2_neg⟩ | ⟨hu2_neg, _⟩
      · right
        have hv2_pos_vu : orient2d (S.pt q'.v) (S.pt q'.u) (S.pt q'.v2) > 0 := by
          rw [orient2d_swap_ab]; omega
        have heq_cv2 : c = q'.v2 :=
          triangulation_empty_triangle_unique S T
            hfq'.v_lt_n (Nat.lt_trans hfq'.u_lt_v hfq'.v_lt_n) hc hfq'.v2_lt_n
            (Ne.symm h_qu_ne_qv) h_qv_ne_c h_qu_ne_c hfq'.v_ne_v2 hfq'.u_ne_v2
            ⟨hc_pos_vu, hv2_pos_vu⟩ h_vc h_uc hq'_vv2 hq'_uv2
            (fun hne => (hemp_uvc q'.v2 hfq'.v2_lt_n
              (Ne.symm hfq'.u_ne_v2) (Ne.symm hfq'.v_ne_v2) (Ne.symm hne)).2 hc_pos_vu)
            (fun hne => (hte_q'.2 c hc (Ne.symm h_qu_ne_c) (Ne.symm h_qv_ne_c) hne).2 hv2_pos_vu)
        subst heq_cv2; rfl
      · left
        have hu2_pos_vu : orient2d (S.pt q'.v) (S.pt q'.u) (S.pt q'.u2) > 0 := by
          rw [orient2d_swap_ab]; omega
        have heq_cu2 : c = q'.u2 :=
          triangulation_empty_triangle_unique S T
            hfq'.v_lt_n (Nat.lt_trans hfq'.u_lt_v hfq'.v_lt_n) hc
            (Nat.lt_trans hfq'.u2_lt_v2 hfq'.v2_lt_n)
            (Ne.symm h_qu_ne_qv) h_qv_ne_c h_qu_ne_c hfq'.v_ne_u2 hfq'.u_ne_u2
            ⟨hc_pos_vu, hu2_pos_vu⟩ h_vc h_uc hq'_vu2 hq'_uu2
            (fun hne => (hemp_uvc q'.u2 (Nat.lt_trans hfq'.u2_lt_v2 hfq'.v2_lt_n)
              (Ne.symm hfq'.u_ne_u2) (Ne.symm hfq'.v_ne_u2) (Ne.symm hne)).2 hc_pos_vu)
            (fun hne => (hte_q'.1 c hc (Ne.symm h_qu_ne_c) (Ne.symm h_qv_ne_c) hne).2 hu2_pos_vu)
        subst heq_cu2; rfl
  -- Now dispatch the 4 boundary edges of `q`!
  have hb_q := hq.2.2
  have hq_uv : canonEdge q.u q.v ∈ T.edges := by
    have : canonEdge q.u q.v = q.oldDiag := by
      unfold canonEdge Flip.oldDiag; have := Nat.le_of_lt hfq.u_lt_v; simp [this]
    rw [this]; exact hq.2.1
  have hq_uu2 : canonEdge q.u q.u2 ∈ T.edges := hb_q _ (by simp [Flip.boundary])
  have hq_uv2 : canonEdge q.u q.v2 ∈ T.edges := hb_q _ (by simp [Flip.boundary])
  have hq_vu2 : canonEdge q.v q.u2 ∈ T.edges := hb_q _ (by simp [Flip.boundary])
  have hq_vv2 : canonEdge q.v q.v2 ∈ T.edges := hb_q _ (by simp [Flip.boundary])
  have hu_lt : q.u < S.n := Nat.lt_trans hfq.u_lt_v hfq.v_lt_n
  have hu2_lt : q.u2 < S.n := Nat.lt_trans hfq.u2_lt_v2 hfq.v2_lt_n
  have huv : q.u ≠ q.v := Nat.ne_of_lt hfq.u_lt_v
  simp only [Flip.boundary, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · -- b = canonEdge q.u q.u2, part of tri1 = {u, v, u2}
    have hres := match_apex q.u q.u2 q.v hu_lt hu2_lt hfq.v_lt_n
      hfq.u_ne_u2 huv (Ne.symm hfq.v_ne_u2) heq.symm hq_uv (by rw [canonEdge_symm]; exact hq_vu2)
      (by
        intro w hw hwu hwu2 hwv
        have ht := hte_q.1 w hw hwu hwv hwu2
        constructor
        · intro hpos
          rw [pointInTriCCW_cyclic (S.pt q.v) (S.pt q.u) (S.pt q.u2)]
          exact ht.2 (by rwa [orient2d_cyclic (S.pt q.v) (S.pt q.u) (S.pt q.u2)] at hpos)
        · intro hpos
          rw [pointInTriCCW_cyclic2 (S.pt q.u) (S.pt q.v) (S.pt q.u2)]
          exact ht.1 (by rwa [orient2d_cyclic2 (S.pt q.u) (S.pt q.v) (S.pt q.u2)] at hpos))
    have htr : sort3 q.u q.u2 q.v = q.tri1 := sort3_perm_swap23 q.u q.v q.u2
    rw [htr] at hres
    unfold flipsShareTriangle
    rcases hres with h | h <;> simp [h]
  · -- b = canonEdge q.u q.v2, part of tri2 = {u, v, v2}
    have hres := match_apex q.u q.v2 q.v hu_lt hfq.v2_lt_n hfq.v_lt_n
      hfq.u_ne_v2 huv (Ne.symm hfq.v_ne_v2) heq.symm hq_uv (by rw [canonEdge_symm]; exact hq_vv2)
      (by
        intro w hw hwu hwv2 hwv
        have ht := hte_q.2 w hw hwu hwv hwv2
        constructor
        · intro hpos
          rw [pointInTriCCW_cyclic (S.pt q.v) (S.pt q.u) (S.pt q.v2)]
          exact ht.2 (by rwa [orient2d_cyclic (S.pt q.v) (S.pt q.u) (S.pt q.v2)] at hpos)
        · intro hpos
          rw [pointInTriCCW_cyclic2 (S.pt q.u) (S.pt q.v) (S.pt q.v2)]
          exact ht.1 (by rwa [orient2d_cyclic2 (S.pt q.u) (S.pt q.v) (S.pt q.v2)] at hpos))
    have htr : sort3 q.u q.v2 q.v = q.tri2 := sort3_perm_swap23 q.u q.v q.v2
    rw [htr] at hres
    unfold flipsShareTriangle
    rcases hres with h | h <;> simp [h]
  · -- b = canonEdge q.v q.u2, part of tri1 = {u, v, u2}
    have hres := match_apex q.v q.u2 q.u hfq.v_lt_n hu2_lt hu_lt
      hfq.v_ne_u2 (Ne.symm huv) (Ne.symm hfq.u_ne_u2) heq.symm
      (by rw [canonEdge_symm]; exact hq_uv) (by rw [canonEdge_symm]; exact hq_uu2)
      (by
        intro w hw hwv hwu2 hwu
        have ht := hte_q.1 w hw hwu hwv hwu2
        constructor
        · intro hpos
          rw [pointInTriCCW_cyclic (S.pt q.u) (S.pt q.v) (S.pt q.u2)]
          exact ht.1 (by rwa [orient2d_cyclic (S.pt q.u) (S.pt q.v) (S.pt q.u2)] at hpos)
        · intro hpos
          rw [pointInTriCCW_cyclic2 (S.pt q.v) (S.pt q.u) (S.pt q.u2)]
          exact ht.2 (by rwa [orient2d_cyclic2 (S.pt q.v) (S.pt q.u) (S.pt q.u2)] at hpos))
    have htr : sort3 q.v q.u2 q.u = q.tri1 := by
      rw [sort3_perm_swap13, sort3_perm_swap23]; rfl
    rw [htr] at hres
    unfold flipsShareTriangle
    rcases hres with h | h <;> simp [h]
  · -- b = canonEdge q.v q.v2, part of tri2 = {u, v, v2}
    have hres := match_apex q.v q.v2 q.u hfq.v_lt_n hfq.v2_lt_n hu_lt
      hfq.v_ne_v2 (Ne.symm huv) (Ne.symm hfq.u_ne_v2) heq.symm
      (by rw [canonEdge_symm]; exact hq_uv) (by rw [canonEdge_symm]; exact hq_uv2)
      (by
        intro w hw hwv hwv2 hwu
        have ht := hte_q.2 w hw hwu hwv hwv2
        constructor
        · intro hpos
          rw [pointInTriCCW_cyclic (S.pt q.u) (S.pt q.v) (S.pt q.v2)]
          exact ht.1 (by rwa [orient2d_cyclic (S.pt q.u) (S.pt q.v) (S.pt q.v2)] at hpos)
        · intro hpos
          rw [pointInTriCCW_cyclic2 (S.pt q.v) (S.pt q.u) (S.pt q.v2)]
          exact ht.2 (by rwa [orient2d_cyclic2 (S.pt q.v) (S.pt q.u) (S.pt q.v2)] at hpos))
    have htr : sort3 q.v q.v2 q.u = q.tri2 := by
      rw [sort3_perm_swap13, sort3_perm_swap23]; rfl
    rw [htr] at hres
    unfold flipsShareTriangle
    rcases hres with h | h <;> simp [h]

/-- In a valid parallel flip `T →[F] T'`, every boundary edge of every `q ∈ F`
    remains present in `T'`. -/
theorem ValidParallelFlip.boundary_in_next {S : PointSet} {T T' : Triangulation S}
    {F : List Flip} (hstep : ValidParallelFlip S T F T')
    {q : Flip} (hq : q ∈ F) {b : Edge} (hb : b ∈ q.boundary) :
    b ∈ T'.edges := by
  have hq_val := hstep.1 q hq
  apply (hstep.2.2 b).mpr
  left
  refine ⟨hq_val.2.2 b hb, ?_⟩
  intro q' hq' heq
  -- Show q ≠ q' (since a boundary edge of q cannot equal q.oldDiag)
  have hne : q ≠ q' := by
    intro hqq'
    subst hqq'
    have hfq := emptyQuadFacts_of_isEmptyConvexQuad hq_val.1
    have := hfq.u_ne_u2; have := hfq.u_ne_v2; have := hfq.v_ne_u2; have := hfq.v_ne_v2
    simp only [Flip.boundary, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
    · unfold Flip.oldDiag canonEdge at heq
      split at heq <;> (have hpair := Prod.mk.inj heq; omega)
  -- Since q ∈ F, q' ∈ F, and q ≠ q', they appear at distinct indices in F, so triangle-disjoint!
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq'
  have hij : i ≠ j := by intro hij; subst hij; exact hne rfl
  have hdisj : flipsShareTriangle F[i] F[j] = false := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hstep.2.1 i j hi hj hlt
    · have hji := hstep.2.1 j i hj hi hgt
      unfold flipsShareTriangle at hji ⊢
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hji ⊢
      exact ⟨⟨⟨Ne.symm hji.1.1.1, Ne.symm hji.1.2⟩, Ne.symm hji.1.1.2⟩, Ne.symm hji.2⟩
  have hshare := boundary_eq_oldDiag_shares_triangle hq_val (hstep.1 _ hq') hb heq
  rw [hdisj] at hshare
  cases hshare

/-! ### Decidable Checker for Concrete Parallel Flip Paths (Upper Bound Witness) -/

def checkUnitFlip (S : PointSet) (T : Triangulation S) (q : Flip) : Bool :=
  isEmptyConvexQuad S q &&
  T.edges.contains q.oldDiag &&
  q.boundary.all (fun b => T.edges.contains b)

def checkPairwiseTriDisjoint (F : List Flip) : Bool :=
  (List.range F.length).all fun i =>
    (List.range F.length).all fun j =>
      !(i < j) ||
      match F[i]?, F[j]? with
      | some qi, some qj => !flipsShareTriangle qi qj
      | _, _ => true

def checkParallelFlip (S : PointSet) (T : Triangulation S) (F : List Flip) (T' : Triangulation S) : Bool :=
  F.all (checkUnitFlip S T) &&
  checkPairwiseTriDisjoint F &&
  (allEdges S.n).all fun e =>
    T'.edges.contains e ==
      ((T.edges.contains e && F.all (fun q => q.oldDiag != e)) ||
       F.any (fun q => q.newDiag == e))

theorem checkParallelFlip_sound (S : PointSet) (T : Triangulation S) (F : List Flip) (T' : Triangulation S)
    (h : checkParallelFlip S T F T' = true) :
    ValidParallelFlip S T F T' := by
  unfold checkParallelFlip checkUnitFlip checkPairwiseTriDisjoint at h
  simp only [Bool.and_eq_true, List.all_eq_true, list_contains_iff,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq] at h
  obtain ⟨⟨hunits, hdisj⟩, htrans⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hunits q hq
    exact ⟨hq1, hq2, hq3⟩
  · intro i j hi hj hij
    have := hdisj i hi j hj
    rcases this with hnot | hok
    · exact absurd hij hnot
    · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hok
      exact hok
  · intro e
    by_cases hval : ValidEdge S.n e
    · have he := htrans e (mem_allEdges_iff.mpr hval)
      have h1 : (T'.edges.contains e = true) ↔ e ∈ T'.edges := list_contains_iff T'.edges e
      have h2 : (((T.edges.contains e && F.all fun q => q.oldDiag != e) ||
                  F.any fun q => q.newDiag == e) = true) ↔
                ((e ∈ T.edges ∧ ∀ q ∈ F, q.oldDiag ≠ e) ∨ ∃ q ∈ F, q.newDiag = e) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, list_contains_iff,
          List.all_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]
      rw [← h1, he, h2]
    · constructor
      · intro hin; exact absurd (T'.valid_edges e hin) hval
      · rintro (⟨hin, _⟩ | ⟨q, hq, rfl⟩)
        · exact absurd (T.valid_edges e hin) hval
        · have hfq := emptyQuadFacts_of_isEmptyConvexQuad (hunits q hq).1.1
          exact absurd ⟨hfq.u2_lt_v2, hfq.v2_lt_n⟩ hval

/-- Decidable checker for all parallel flip steps along a concrete sequence of
    triangulations `states` and parallel flip sets `flips`. -/
def checkSteps (S : PointSet) (states : List (Triangulation S)) (flips : List (List Flip)) : Bool :=
  (List.range flips.length).all fun i =>
    match states[i]?, flips[i]?, states[i + 1]? with
    | some t1, some f, some t2 => checkParallelFlip S t1 f t2
    | _, _, _ => false

theorem checkSteps_sound {S : PointSet} {states : List (Triangulation S)} {flips : List (List Flip)}
    (hlen : states.length = flips.length + 1)
    (hchk : checkSteps S states flips = true) :
    ∀ (i : Nat) (hi : i < flips.length),
      ValidParallelFlip S (states[i]'(by omega)) (flips[i]'hi) (states[i + 1]'(by omega)) := by
  unfold checkSteps at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro i hi
  have hi1 : i < states.length := by omega
  have hi2 : i + 1 < states.length := by omega
  have hstep := hchk i hi
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi2] at hstep
  exact checkParallelFlip_sound S _ _ _ hstep

end ParallelHappyEdge
