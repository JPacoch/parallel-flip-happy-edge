/-
  ParallelHappyEdge/Geom.lean

  Exact integer 2D computational geometry for planar triangulations:
  - Exact `Int` points and `orient2d` determinant (zero floating point)
  - Strict general position (distinct points, no collinear triples)
  - Proper segment crossing
  - Empty convex quadrilaterals (valid directed edge flips)
  - Rigorous textbook definition of a planar triangulation (maximal planar
    straight-line graph on a finite point set in strict general position)
  - Elementary 2D empty-triangle uniqueness lemma used in SAT soundness
-/

namespace ParallelHappyEdge

/-- A 2D point with exact integer coordinates. -/
abbrev Point := Int × Int

/-- An undirected edge represented canonically as `(u, v)` with `u < v`. -/
abbrev Edge := Nat × Nat

/-- Canonicalize an unordered pair of vertex indices as `(min u v, max u v)`. -/
def canonEdge (u v : Nat) : Edge :=
  if u ≤ v then (u, v) else (v, u)

/-- Exact signed twice-area orientation predicate for `(a, b, c)`.
    Positive iff `(a, b, c)` is strictly counter-clockwise,
    negative iff strictly clockwise, zero iff collinear. -/
def orient2d (a b c : Point) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-! ### Small self-contained List helpers (Mathlib-free, kernel-friendly) -/

theorem list_getD_eq {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem list_contains_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => simp only [List.contains, List.elem_nil, Bool.false_eq_true, List.not_mem_nil]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (a == x)
    · have hne : a ≠ x := by intro heq; subst heq; simp at h
      simp only [hne, false_or]
      exact ih
    · have heq : a = x := beq_iff_eq.mp h
      simp [heq]

def listNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupBool xs

theorem listNodupBool_sound {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (h : listNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    have := (list_contains_iff xs x).mpr hmem
    rw [h.1] at this
    cases this

/-! ### Algebraic symmetry properties of `orient2d` -/

theorem orient2d_swap_bc (a b c : Point) : orient2d a c b = - orient2d a b c := by
  simp only [orient2d]
  have h1 : (c.1 - a.1) * (b.2 - a.2) = (b.2 - a.2) * (c.1 - a.1) := Int.mul_comm _ _
  have h2 : (c.2 - a.2) * (b.1 - a.1) = (b.1 - a.1) * (c.2 - a.2) := Int.mul_comm _ _
  omega

theorem orient2d_cyclic (a b c : Point) : orient2d b c a = orient2d a b c := by
  simp only [orient2d]
  have e1 : (c.1 - b.1) * (a.2 - b.2) =
            c.1 * a.2 - c.1 * b.2 - b.1 * a.2 + b.1 * b.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (c.2 - b.2) * (a.1 - b.1) =
            c.2 * a.1 - c.2 * b.1 - b.2 * a.1 + b.2 * b.1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e3 : (b.1 - a.1) * (c.2 - a.2) =
            b.1 * c.2 - b.1 * a.2 - a.1 * c.2 + a.1 * a.2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e4 : (b.2 - a.2) * (c.1 - a.1) =
            b.2 * c.1 - b.2 * a.1 - a.2 * c.1 + a.2 * a.1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [e1, e2, e3, e4]
  have m1 : c.1 * a.2 = a.2 * c.1 := Int.mul_comm _ _
  have m2 : c.1 * b.2 = b.2 * c.1 := Int.mul_comm _ _
  have m3 : b.1 * b.2 = b.2 * b.1 := Int.mul_comm _ _
  have m4 : c.2 * a.1 = a.1 * c.2 := Int.mul_comm _ _
  have m5 : c.2 * b.1 = b.1 * c.2 := Int.mul_comm _ _
  have m6 : a.1 * a.2 = a.2 * a.1 := Int.mul_comm _ _
  omega

theorem orient2d_cyclic2 (a b c : Point) : orient2d c a b = orient2d a b c := by
  rw [orient2d_cyclic b c a, orient2d_cyclic a b c]

theorem orient2d_swap_ab (a b c : Point) : orient2d b a c = - orient2d a b c := by
  rw [← orient2d_cyclic b a c, orient2d_swap_bc a b c]

theorem orient2d_swap_ac (a b c : Point) : orient2d c b a = - orient2d a b c := by
  rw [← orient2d_cyclic c b a, orient2d_swap_ab a b c]

theorem orient2d_self_ab (a c : Point) : orient2d a a c = 0 := by
  simp [orient2d]

theorem orient2d_self_bc (a b : Point) : orient2d a b b = 0 := by
  rw [← orient2d_cyclic a b b, orient2d_self_ab]

theorem orient2d_self_ac (a b : Point) : orient2d a b a = 0 := by
  rw [← orient2d_cyclic2 a b a, orient2d_self_ab]

/-! ### Proper segment crossing -/

/-- Two open segments `(a, b)` and `(c, d)` properly cross iff
    `c, d` lie on strictly opposite sides of line `ab` AND
    `a, b` lie on strictly opposite sides of line `cd`. -/
def segmentsCross (a b c d : Point) : Bool :=
  let o1 := orient2d a b c
  let o2 := orient2d a b d
  let o3 := orient2d c d a
  let o4 := orient2d c d b
  ((o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0)) &&
  ((o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0))

theorem segmentsCross_comm (a b c d : Point) :
    segmentsCross c d a b = segmentsCross a b c d := by
  simp only [segmentsCross, Bool.and_comm]

theorem segmentsCross_swap_ab (a b c d : Point) :
    segmentsCross b a c d = segmentsCross a b c d := by
  apply Bool.eq_iff_iff.mpr
  unfold segmentsCross
  rw [orient2d_swap_ab a b c, orient2d_swap_ab a b d]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem segmentsCross_swap_cd (a b c d : Point) :
    segmentsCross a b d c = segmentsCross a b c d := by
  rw [segmentsCross_comm, segmentsCross_swap_ab, segmentsCross_comm]

theorem segmentsCross_irrefl (a b : Point) : segmentsCross a b a b = false := by
  simp [segmentsCross, orient2d_self_ac]

/-! ### Finite point sets in strict general position -/

/-- All points in `pts` are pairwise distinct. -/
def AllDistinct (pts : List Point) : Prop :=
  ∀ (i j : Nat) (hi : i < pts.length) (hj : j < pts.length),
    i < j → pts[i] ≠ pts[j]

/-- No three points in `pts` are collinear. -/
def InGeneralPosition (pts : List Point) : Prop :=
  ∀ (i j k : Nat) (hi : i < pts.length) (hj : j < pts.length) (hk : k < pts.length),
    i < j → j < k → orient2d pts[i] pts[j] pts[k] ≠ 0

/-- A finite 2D integer point set in strict general position. -/
structure PointSet where
  pts : List Point
  all_distinct : AllDistinct pts
  general_position : InGeneralPosition pts

def PointSet.n (S : PointSet) : Nat := S.pts.length

/-- Point lookup by index (returns `(0, 0)` out of bounds; always used with `i < S.n`). -/
def PointSet.pt (S : PointSet) (i : Nat) : Point :=
  S.pts.getD i (0, 0)

theorem PointSet.pt_eq_getElem (S : PointSet) {i : Nat} (hi : i < S.n) :
    S.pt i = S.pts[i] :=
  list_getD_eq S.pts (0, 0) hi

/-- Any three pairwise distinct vertex indices of a `PointSet` are non-collinear. -/
theorem PointSet.orient2d_ne_zero (S : PointSet) {i j k : Nat}
    (hi : i < S.n) (hj : j < S.n) (hk : k < S.n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient2d (S.pt i) (S.pt j) (S.pt k) ≠ 0 := by
  rw [S.pt_eq_getElem hi, S.pt_eq_getElem hj, S.pt_eq_getElem hk]
  have gp := S.general_position
  by_cases h1 : i < j
  · by_cases h2 : j < k
    · exact gp i j k hi hj hk h1 h2
    · have hkj : k < j := by omega
      by_cases h3 : i < k
      · rw [orient2d_swap_bc]; intro h; exact gp i k j hi hk hj h3 hkj (by omega)
      · have hki : k < i := by omega
        rw [← orient2d_cyclic2]; exact gp k i j hk hi hj hki h1
  · have hji : j < i := by omega
    by_cases h2 : i < k
    · rw [orient2d_swap_ab]; intro h; exact gp j i k hj hi hk hji h2 (by omega)
    · have hki : k < i := by omega
      by_cases h3 : j < k
      · rw [← orient2d_cyclic]; exact gp j k i hj hk hi h3 hki
      · have hkj : k < j := by omega
        rw [orient2d_swap_ac]; intro h; exact gp k j i hk hj hi hkj hji (by omega)

/-- Decidable Bool checker for `AllDistinct` and `InGeneralPosition`. -/
def checkGeneralPosition (pts : List Point) : Bool :=
  let n := pts.length
  let distinctOk := (List.range n).all fun i =>
    (List.range n).all fun j =>
      !(i < j) || pts.getD i (0, 0) != pts.getD j (0, 0)
  let nonCollinearOk := (List.range n).all fun i =>
    (List.range n).all fun j =>
      !(i < j) ||
      (List.range n).all fun k =>
        !(j < k) || orient2d (pts.getD i (0, 0)) (pts.getD j (0, 0)) (pts.getD k (0, 0)) != 0
  distinctOk && nonCollinearOk

theorem checkGeneralPosition_sound {pts : List Point}
    (h : checkGeneralPosition pts = true) :
    AllDistinct pts ∧ InGeneralPosition pts := by
  unfold checkGeneralPosition at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
  obtain ⟨hd, hnc⟩ := h
  constructor
  · intro i j hi hj hij
    have := hd i hi j hj
    rcases this with hnot | hne
    · exact absurd hij hnot
    · rwa [list_getD_eq pts (0, 0) hi, list_getD_eq pts (0, 0) hj] at hne
  · intro i j k hi hj hk hij hjk
    have := hnc i hi j hj
    rcases this with hnot | hinner
    · exact absurd hij hnot
    · have := hinner k hk
      rcases this with hnot2 | hne
      · exact absurd hjk hnot2
      · rwa [list_getD_eq pts (0, 0) hi,
             list_getD_eq pts (0, 0) hj,
             list_getD_eq pts (0, 0) hk] at hne

/-- Construct a `PointSet` from a verified coordinate list.
    Note: projections are applied inside the `Prop` fields so `(mkPointSet pts h).pts`
    reduces definitionally to `pts` inside Lean's kernel! -/
def mkPointSet (pts : List Point) (h : checkGeneralPosition pts = true) : PointSet :=
  ⟨pts, (checkGeneralPosition_sound h).1, (checkGeneralPosition_sound h).2⟩

/-! ### Canonical edges and crossing predicates -/

/-- A valid canonical edge on `n` vertices satisfies `u < v < n`. -/
def ValidEdge (n : Nat) (e : Edge) : Prop :=
  e.1 < e.2 ∧ e.2 < n

def validEdgeBool (n : Nat) (e : Edge) : Bool :=
  e.1 < e.2 && e.2 < n

theorem validEdgeBool_iff (n : Nat) (e : Edge) :
    validEdgeBool n e = true ↔ ValidEdge n e := by
  simp [validEdgeBool, ValidEdge]

theorem canonEdge_valid {n u v : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    ValidEdge n (canonEdge u v) := by
  unfold canonEdge ValidEdge
  split <;> omega

theorem canonEdge_symm (u v : Nat) : canonEdge u v = canonEdge v u := by
  unfold canonEdge
  split <;> split <;> try rfl
  · rename_i h1 h2; have : u = v := by omega
    subst this; rfl
  · omega

/-- Proper crossing of two edges on point set `S`. -/
def edgesCross (S : PointSet) (e₁ e₂ : Edge) : Bool :=
  segmentsCross (S.pt e₁.1) (S.pt e₁.2) (S.pt e₂.1) (S.pt e₂.2)

theorem edgesCross_comm (S : PointSet) (e₁ e₂ : Edge) :
    edgesCross S e₁ e₂ = edgesCross S e₂ e₁ :=
  segmentsCross_comm _ _ _ _

theorem edgesCross_canon (S : PointSet) (a b c d : Nat) :
    edgesCross S (canonEdge a b) (canonEdge c d) =
    segmentsCross (S.pt a) (S.pt b) (S.pt c) (S.pt d) := by
  unfold edgesCross canonEdge
  split <;> split
  · rfl
  · exact segmentsCross_swap_cd _ _ _ _
  · exact segmentsCross_swap_ab _ _ _ _
  · rw [segmentsCross_swap_ab, segmentsCross_swap_cd]

/-- All canonical edges `(u, v)` with `0 ≤ u < v < n` in exact lexicographical order. -/
def allEdges (n : Nat) : List Edge :=
  (List.range n).flatMap fun u =>
    (List.range (n - u - 1)).map fun d => (u, u + 1 + d)

theorem mem_allEdges_iff {n : Nat} {e : Edge} :
    e ∈ allEdges n ↔ ValidEdge n e := by
  unfold allEdges ValidEdge
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨u, hu, d, hd, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨e.1, by omega, e.2 - e.1 - 1, by omega, ?_⟩
    cases e; simp; omega

/-! ### Triangulations (Maximal Planar Straight-Line Graphs) -/

/-- A planar triangulation of a finite point set `S` in strict general position:
    a maximal planar straight-line graph on vertex set `0 ..< S.n`. -/
structure Triangulation (S : PointSet) where
  edges : List Edge
  nodup : edges.Nodup
  valid_edges : ∀ e ∈ edges, ValidEdge S.n e
  non_crossing : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, edgesCross S e₁ e₂ = false
  maximal : ∀ e : Edge, ValidEdge S.n e →
    e ∈ edges ∨ ∃ e' ∈ edges, edgesCross S e e' = true

/-- Decidable checker verifying all triangulation invariants for a candidate edge list. -/
def checkTriangulation (S : PointSet) (edges : List Edge) : Bool :=
  listNodupBool edges &&
  edges.all (validEdgeBool S.n) &&
  edges.all (fun e₁ => edges.all fun e₂ => !edgesCross S e₁ e₂) &&
  (allEdges S.n).all (fun e => edges.contains e || edges.any fun e' => edgesCross S e e')

theorem checkTriangulation_sound (S : PointSet) {edges : List Edge}
    (h : checkTriangulation S edges = true) :
    edges.Nodup ∧
    (∀ e ∈ edges, ValidEdge S.n e) ∧
    (∀ e₁ ∈ edges, ∀ e₂ ∈ edges, edgesCross S e₁ e₂ = false) ∧
    (∀ e : Edge, ValidEdge S.n e → e ∈ edges ∨ ∃ e' ∈ edges, edgesCross S e e' = true) := by
  unfold checkTriangulation at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨hnd, hval⟩, hnc⟩, hmax⟩ := h
  refine ⟨listNodupBool_sound hnd, ?_, hnc, ?_⟩
  · intro e he
    exact (validEdgeBool_iff S.n e).mp (hval e he)
  · intro e he
    rcases hmax e (mem_allEdges_iff.mpr he) with hc | hcr
    · exact Or.inl ((list_contains_iff edges e).mp hc)
    · exact Or.inr hcr

/-- Construct a `Triangulation S` from a verified edge list.
    Note: projections are applied inside the `Prop` fields so `(mkTriangulation S edges h).edges`
    reduces definitionally to `edges` inside Lean's kernel! -/
def mkTriangulation (S : PointSet) (edges : List Edge)
    (h : checkTriangulation S edges = true) : Triangulation S :=
  ⟨edges,
   (checkTriangulation_sound S h).1,
   (checkTriangulation_sound S h).2.1,
   (checkTriangulation_sound S h).2.2.1,
   (checkTriangulation_sound S h).2.2.2⟩

/-! ### Empty Convex Quadrilaterals & Directed Flips -/

/-- A directed diagonal flip replacing `oldDiag = (u, v)` (`u < v`) with
    `newDiag = (u2, v2)` (`u2 < v2`). -/
structure Flip where
  u : Nat
  v : Nat
  u2 : Nat
  v2 : Nat
  deriving DecidableEq, Repr

def Flip.oldDiag (q : Flip) : Edge := (q.u, q.v)
def Flip.newDiag (q : Flip) : Edge := (q.u2, q.v2)

/-- The 4 boundary edges of `q` in fixed canonical order matching Rust `cnf.rs`. -/
def Flip.boundary (q : Flip) : List Edge :=
  [canonEdge q.u q.u2, canonEdge q.u q.v2, canonEdge q.v q.u2, canonEdge q.v q.v2]

/-- Check whether `(a, b, c, d)` in CCW order is a strictly convex quadrilateral. -/
def isCCWQuad (a b c d : Point) : Bool :=
  orient2d a b c > 0 && orient2d b c d > 0 && orient2d c d a > 0 && orient2d d a b > 0

/-- Check whether point `p` lies inside or on the boundary of CCW triangle `(a, b, c)`. -/
def pointInTriCCW (a b c p : Point) : Bool :=
  orient2d a b p ≥ 0 && orient2d b c p ≥ 0 && orient2d c a p ≥ 0

/-- Check whether `q = (u, v -> u2, v2)` is a valid directed flip of an empty
    strictly convex quadrilateral in `S`.
    Note: for a strictly convex CCW quad `(pu, b1, pv, b2)`,
    `conv{pu, b1, pv, b2} = Δ(pu, b1, pv) ∪ Δ(pv, b2, pu)`,
    so checking both triangles empty is exact and equivalent to checking the closed quad. -/
def isEmptyConvexQuad (S : PointSet) (q : Flip) : Bool :=
  if !(q.u < q.v && q.v < S.n && q.u2 < q.v2 && q.v2 < S.n) then false
  else if q.u == q.u2 || q.u == q.v2 || q.v == q.u2 || q.v == q.v2 then false
  else
    let pu := S.pt q.u
    let pv := S.pt q.v
    let pu2 := S.pt q.u2
    let pv2 := S.pt q.v2
    if !segmentsCross pu pv pu2 pv2 then false
    else
      let (b1, b2) := if orient2d pu pv pu2 < 0 then (pu2, pv2) else (pv2, pu2)
      isCCWQuad pu b1 pv b2 &&
      (List.range S.n).all fun w =>
        w == q.u || w == q.v || w == q.u2 || w == q.v2 ||
        (!pointInTriCCW pu b1 pv (S.pt w) && !pointInTriCCW pv b2 pu (S.pt w))

/-- All valid directed empty convex quadrilateral flips of `S`,
    in exact lexicographical order of `(u, v, u2, v2)`. -/
def allFlips (S : PointSet) : List Flip :=
  (allEdges S.n).flatMap fun old =>
    (allEdges S.n).filterMap fun nw =>
      let q : Flip := ⟨old.1, old.2, nw.1, nw.2⟩
      if isEmptyConvexQuad S q then some q else none

theorem mem_allFlips_iff (S : PointSet) (q : Flip) :
    q ∈ allFlips S ↔ isEmptyConvexQuad S q = true := by
  unfold allFlips
  simp only [List.mem_flatMap, List.mem_filterMap, mem_allEdges_iff]
  constructor
  · rintro ⟨old, _, nw, _, hif⟩
    split at hif
    · rename_i hq
      cases hif
      exact hq
    · cases hif
  · intro hq
    have hbounds : q.u < q.v ∧ q.v < S.n ∧ q.u2 < q.v2 ∧ q.v2 < S.n := by
      unfold isEmptyConvexQuad at hq
      split at hq
      · cases hq
      · rename_i hnot
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
        omega
    refine ⟨(q.u, q.v), ⟨hbounds.1, hbounds.2.1⟩, (q.u2, q.v2), ⟨hbounds.2.2.1, hbounds.2.2.2⟩, ?_⟩
    cases q
    simp [hq]

/-- Sort a triple of natural numbers into non-decreasing order (canonical unordered triangle). -/
def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

theorem sort3_perm_swap12 (a b c : Nat) : sort3 b a c = sort3 a b c := by
  unfold sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;>
  by_cases h3 : a ≤ c <;> by_cases h4 : b ≤ c <;>
  simp [h1, h2, h3, h4] <;> omega

theorem sort3_perm_swap23 (a b c : Nat) : sort3 a c b = sort3 a b c := by
  unfold sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : a ≤ c <;>
  by_cases h3 : b ≤ c <;> by_cases h4 : c ≤ b <;>
  simp [h1, h2, h3, h4] <;> omega

theorem sort3_perm_swap13 (a b c : Nat) : sort3 c b a = sort3 a b c := by
  rw [sort3_perm_swap12, sort3_perm_swap23, sort3_perm_swap12]

/-- The two triangles of a flip `q = (u, v -> u2, v2)`. -/
def Flip.tri1 (q : Flip) : Nat × Nat × Nat := sort3 q.u q.v q.u2
def Flip.tri2 (q : Flip) : Nat × Nat × Nat := sort3 q.u q.v q.v2

/-- Two flips conflict iff they share at least one triangle. -/
def flipsShareTriangle (q₁ q₂ : Flip) : Bool :=
  q₁.tri1 == q₂.tri1 || q₁.tri1 == q₂.tri2 ||
  q₁.tri2 == q₂.tri1 || q₁.tri2 == q₂.tri2

/-! ### Key Geometric Lemma: Uniqueness of Empty Triangle on One Side of an Edge -/

/-- Pure 2D orientation lemma (4-case sign split):
    If `v` and `x` are two distinct points on the same strict positive side of `a → b`,
    both triangles `(a, b, v)` and `(a, b, x)` are empty of each other, and the four
    edges `{av, bv, ax, bx}` belong to a non-crossing edge set (in particular, `av` does
    not cross `bx` and `ax` does not cross `bv`), then `v` and `x` cannot be distinct
    non-collinear points (contradiction). -/
theorem empty_triangle_same_side_unique
    (a b v x : Point)
    (h_abv : orient2d a b v > 0)
    (h_abx : orient2d a b x > 0)
    (h_axv_ne : orient2d a x v ≠ 0)
    (h_bxv_ne : orient2d b x v ≠ 0)
    (h_x_not_in_abv : pointInTriCCW a b v x = false)
    (h_v_not_in_abx : pointInTriCCW a b x v = false)
    (h_no_cross_ax_bv : segmentsCross a x b v = false)
    (h_no_cross_av_bx : segmentsCross a v b x = false) : False := by
  have hs1 : orient2d a x v < 0 ∨ orient2d a x v > 0 := by omega
  have hs2 : orient2d b x v < 0 ∨ orient2d b x v > 0 := by omega
  rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
  · -- Case: orient2d a x v < 0 and orient2d b x v < 0 -> segments a-v and b-x strictly cross
    have c1 : orient2d a v b < 0 := by rw [orient2d_swap_bc]; omega
    have c2 : orient2d a v x > 0 := by rw [orient2d_swap_bc]; omega
    have c3 : orient2d b x a > 0 := by rw [orient2d_cyclic]; exact h_abx
    have c4 : orient2d b x v < 0 := h2
    have hcross : segmentsCross a v b x = true := by
      unfold segmentsCross
      simp [c1, c2, c3, c4]
    rw [h_no_cross_av_bx] at hcross
    cases hcross
  · -- Case: orient2d a x v < 0 and orient2d b x v > 0 -> v lies inside CCW triangle (a, b, x)
    have t1 : orient2d a b v ≥ 0 := by omega
    have t2 : orient2d b x v ≥ 0 := by omega
    have t3 : orient2d x a v ≥ 0 := by rw [orient2d_swap_ab]; omega
    have hin : pointInTriCCW a b x v = true := by
      unfold pointInTriCCW
      simp [t1, t2, t3]
    rw [h_v_not_in_abx] at hin
    cases hin
  · -- Case: orient2d a x v > 0 and orient2d b x v < 0 -> x lies inside CCW triangle (a, b, v)
    have t1 : orient2d a b x ≥ 0 := by omega
    have t2 : orient2d b v x ≥ 0 := by rw [orient2d_swap_bc]; omega
    have t3 : orient2d v a x ≥ 0 := by rw [orient2d_cyclic2]; omega
    have hin : pointInTriCCW a b v x = true := by
      unfold pointInTriCCW
      simp [t1, t2, t3]
    rw [h_x_not_in_abv] at hin
    cases hin
  · -- Case: orient2d a x v > 0 and orient2d b x v > 0 -> segments a-x and b-v strictly cross
    have c1 : orient2d a x b < 0 := by rw [orient2d_swap_bc]; omega
    have c2 : orient2d a x v > 0 := h1
    have c3 : orient2d b v a > 0 := by rw [orient2d_cyclic]; exact h_abv
    have c4 : orient2d b v x < 0 := by rw [orient2d_swap_bc]; omega
    have hcross : segmentsCross a x b v = true := by
      unfold segmentsCross
      simp [c1, c2, c3, c4]
    rw [h_no_cross_ax_bv] at hcross
    cases hcross

/-- Helper: unpack basic structural facts from `isEmptyConvexQuad S q = true`. -/
structure EmptyQuadFacts (S : PointSet) (q : Flip) : Prop where
  u_lt_v : q.u < q.v
  v_lt_n : q.v < S.n
  u2_lt_v2 : q.u2 < q.v2
  v2_lt_n : q.v2 < S.n
  u_ne_u2 : q.u ≠ q.u2
  u_ne_v2 : q.u ≠ q.v2
  v_ne_u2 : q.v ≠ q.u2
  v_ne_v2 : q.v ≠ q.v2
  diags_cross : segmentsCross (S.pt q.u) (S.pt q.v) (S.pt q.u2) (S.pt q.v2) = true
  empty_tri_u2 : ∀ w < S.n, w ≠ q.u → w ≠ q.v → w ≠ q.u2 → w ≠ q.v2 →
    (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) > 0 →
      pointInTriCCW (S.pt q.u) (S.pt q.v) (S.pt q.u2) (S.pt w) = false) ∧
    (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.u2) > 0 →
      pointInTriCCW (S.pt q.v) (S.pt q.u) (S.pt q.u2) (S.pt w) = false)
  empty_tri_v2 : ∀ w < S.n, w ≠ q.u → w ≠ q.v → w ≠ q.u2 → w ≠ q.v2 →
    (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) > 0 →
      pointInTriCCW (S.pt q.u) (S.pt q.v) (S.pt q.v2) (S.pt w) = false) ∧
    (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.v2) > 0 →
      pointInTriCCW (S.pt q.v) (S.pt q.u) (S.pt q.v2) (S.pt w) = false)

theorem pointInTriCCW_cyclic (a b c p : Point) :
    pointInTriCCW b c a p = pointInTriCCW a b c p := by
  apply Bool.eq_iff_iff.mpr
  unfold pointInTriCCW
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨h3, h1⟩, h2⟩
  · exact ⟨⟨h2, h3⟩, h1⟩

theorem pointInTriCCW_cyclic2 (a b c p : Point) :
    pointInTriCCW c a b p = pointInTriCCW a b c p := by
  rw [pointInTriCCW_cyclic b c a p, pointInTriCCW_cyclic a b c p]

theorem emptyQuadFacts_of_isEmptyConvexQuad {S : PointSet} {q : Flip}
    (hq : isEmptyConvexQuad S q = true) : EmptyQuadFacts S q := by
  unfold isEmptyConvexQuad at hq
  split at hq
  · cases hq
  · rename_i h1
    split at hq
    · cases hq
    · rename_i h2
      dsimp only at hq
      split at hq
      · cases hq
      · rename_i h3
        have hb : q.u < q.v ∧ q.v < S.n ∧ q.u2 < q.v2 ∧ q.v2 < S.n := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
          omega
        have hd : q.u ≠ q.u2 ∧ q.u ≠ q.v2 ∧ q.v ≠ q.u2 ∧ q.v ≠ q.v2 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at h2
          omega
        have hcross : segmentsCross (S.pt q.u) (S.pt q.v) (S.pt q.u2) (S.pt q.v2) = true := by
          simpa using h3
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at hq
        obtain ⟨_hccw, hempty⟩ := hq
        have h_opp : (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) > 0 ∧
                      orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) < 0) ∨
                     (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 ∧
                      orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) > 0) := by
          unfold segmentsCross at hcross
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcross
          exact hcross.1
        refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hcross, ?_, ?_⟩
        · intro w hw hwu hwv hwu2 hwv2
          have hw_e := hempty w hw
          have hw_rest :
              pointInTriCCW (S.pt q.u)
                (if orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 then (S.pt q.u2, S.pt q.v2) else (S.pt q.v2, S.pt q.u2)).1
                (S.pt q.v) (S.pt w) = false ∧
              pointInTriCCW (S.pt q.v)
                (if orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 then (S.pt q.u2, S.pt q.v2) else (S.pt q.v2, S.pt q.u2)).2
                (S.pt q.u) (S.pt w) = false := by
            rcases hw_e with (((rfl | rfl) | rfl) | rfl) | hrest
            · exact absurd rfl hwu
            · exact absurd rfl hwv
            · exact absurd rfl hwu2
            · exact absurd rfl hwv2
            · exact hrest
          constructor
          · intro hpos
            have hnotneg : ¬ (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0) := by omega
            simp only [hnotneg, ↓reduceIte] at hw_rest
            rw [← pointInTriCCW_cyclic]
            exact hw_rest.2
          · intro hpos
            have hneg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 := by
              rw [orient2d_swap_ab] at hpos; omega
            simp only [hneg, ↓reduceIte] at hw_rest
            rw [← pointInTriCCW_cyclic]
            exact hw_rest.1
        · intro w hw hwu hwv hwu2 hwv2
          have hw_e := hempty w hw
          have hw_rest :
              pointInTriCCW (S.pt q.u)
                (if orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 then (S.pt q.u2, S.pt q.v2) else (S.pt q.v2, S.pt q.u2)).1
                (S.pt q.v) (S.pt w) = false ∧
              pointInTriCCW (S.pt q.v)
                (if orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 then (S.pt q.u2, S.pt q.v2) else (S.pt q.v2, S.pt q.u2)).2
                (S.pt q.u) (S.pt w) = false := by
            rcases hw_e with (((rfl | rfl) | rfl) | rfl) | hrest
            · exact absurd rfl hwu
            · exact absurd rfl hwv
            · exact absurd rfl hwu2
            · exact absurd rfl hwv2
            · exact hrest
          constructor
          · intro hpos
            have hneg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 := by
              rcases h_opp with ⟨_, hbad⟩ | ⟨hok, _⟩
              · omega
              · exact hok
            simp only [hneg, ↓reduceIte] at hw_rest
            rw [← pointInTriCCW_cyclic]
            exact hw_rest.2
          · intro hpos
            have hnotneg : ¬ (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0) := by
              have hv2neg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) < 0 := by
                rw [orient2d_swap_ab] at hpos; omega
              rcases h_opp with ⟨hok, _⟩ | ⟨_, hbad⟩
              · omega
              · omega
            simp only [hnotneg, ↓reduceIte] at hw_rest
            rw [← pointInTriCCW_cyclic]
            exact hw_rest.1

/-- Furthermore, the fourth vertex of an empty convex quad is strictly on the opposite side
    of the diagonal from the other apex, so it cannot lie in the opposite triangle either! -/
theorem EmptyQuadFacts.other_apex_not_in_tri {S : PointSet} {q : Flip}
    (hf : EmptyQuadFacts S q) :
    (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) > 0 →
      pointInTriCCW (S.pt q.u) (S.pt q.v) (S.pt q.u2) (S.pt q.v2) = false) ∧
    (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.u2) > 0 →
      pointInTriCCW (S.pt q.v) (S.pt q.u) (S.pt q.u2) (S.pt q.v2) = false) ∧
    (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) > 0 →
      pointInTriCCW (S.pt q.u) (S.pt q.v) (S.pt q.v2) (S.pt q.u2) = false) ∧
    (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.v2) > 0 →
      pointInTriCCW (S.pt q.v) (S.pt q.u) (S.pt q.v2) (S.pt q.u2) = false) := by
  have hcross := hf.diags_cross
  unfold segmentsCross at hcross
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcross
  have h_opp := hcross.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    have hneg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) < 0 := by omega
    unfold pointInTriCCW
    have : ¬ (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) ≥ 0) := by omega
    simp [this]
  · intro hpos
    have hu2neg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 := by
      rw [orient2d_swap_ab] at hpos; omega
    have hv2pos : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) > 0 := by omega
    have hneg : orient2d (S.pt q.v) (S.pt q.u) (S.pt q.v2) < 0 := by
      rw [orient2d_swap_ab]; omega
    unfold pointInTriCCW
    have : ¬ (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.v2) ≥ 0) := by omega
    simp [this]
  · intro hpos
    have hneg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) < 0 := by omega
    unfold pointInTriCCW
    have : ¬ (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) ≥ 0) := by omega
    simp [this]
  · intro hpos
    have hv2neg : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) < 0 := by
      rw [orient2d_swap_ab] at hpos; omega
    have hu2pos : orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) > 0 := by omega
    have hneg : orient2d (S.pt q.v) (S.pt q.u) (S.pt q.u2) < 0 := by
      rw [orient2d_swap_ab]; omega
    unfold pointInTriCCW
    have : ¬ (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.u2) ≥ 0) := by omega
    simp [this]

/-- In any empty convex quad `q`, a point `w ≠ a, b, c` (even if `w` is the 4th vertex of `q`)
    cannot lie inside the CCW triangle formed by `(a, b, c)` where `{a, b, c}` is one of the
    two triangles of `q`! -/
theorem EmptyQuadFacts.tri_empty_of_any {S : PointSet} {q : Flip}
    (hf : EmptyQuadFacts S q) :
    (∀ w < S.n, w ≠ q.u → w ≠ q.v → w ≠ q.u2 →
      (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.u2) > 0 →
        pointInTriCCW (S.pt q.u) (S.pt q.v) (S.pt q.u2) (S.pt w) = false) ∧
      (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.u2) > 0 →
        pointInTriCCW (S.pt q.v) (S.pt q.u) (S.pt q.u2) (S.pt w) = false)) ∧
    (∀ w < S.n, w ≠ q.u → w ≠ q.v → w ≠ q.v2 →
      (orient2d (S.pt q.u) (S.pt q.v) (S.pt q.v2) > 0 →
        pointInTriCCW (S.pt q.u) (S.pt q.v) (S.pt q.v2) (S.pt w) = false) ∧
      (orient2d (S.pt q.v) (S.pt q.u) (S.pt q.v2) > 0 →
        pointInTriCCW (S.pt q.v) (S.pt q.u) (S.pt q.v2) (S.pt w) = false)) := by
  have hoa := hf.other_apex_not_in_tri
  constructor
  · intro w hw hwu hwv hwu2
    by_cases hwv2 : w = q.v2
    · subst hwv2; exact ⟨hoa.1, hoa.2.1⟩
    · exact hf.empty_tri_u2 w hw hwu hwv hwu2 hwv2
  · intro w hw hwu hwv hwv2
    by_cases hwu2 : w = q.u2
    · subst hwu2; exact ⟨hoa.2.2.1, hoa.2.2.2⟩
    · exact hf.empty_tri_v2 w hw hwu hwv hwu2 hwv2

/-- Generalized empty-triangle uniqueness for ANY two vertices `a, b < S.n` and two apices
    `v, x < S.n` forming two empty triangles `(a, b, v)` and `(a, b, x)` in a triangulation `T`
    on the SAME strict side of `a → b`: we must have `v = x`. -/
theorem triangulation_empty_triangle_unique
    (S : PointSet) (T : Triangulation S)
    {a b v x : Nat} (ha : a < S.n) (hb : b < S.n) (hv : v < S.n) (hx : x < S.n)
    (_hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) (hax : a ≠ x) (hbx : b ≠ x)
    (h_same_side : orient2d (S.pt a) (S.pt b) (S.pt v) > 0 ∧
                   orient2d (S.pt a) (S.pt b) (S.pt x) > 0)
    (he_av : canonEdge a v ∈ T.edges) (he_bv : canonEdge b v ∈ T.edges)
    (he_ax : canonEdge a x ∈ T.edges) (he_bx : canonEdge b x ∈ T.edges)
    (h_empty_v : v ≠ x → pointInTriCCW (S.pt a) (S.pt b) (S.pt v) (S.pt x) = false)
    (h_empty_x : v ≠ x → pointInTriCCW (S.pt a) (S.pt b) (S.pt x) (S.pt v) = false) :
    v = x := by
  apply Decidable.byContradiction
  intro hne
  have haxv : orient2d (S.pt a) (S.pt x) (S.pt v) ≠ 0 :=
    S.orient2d_ne_zero ha hx hv hax (Ne.symm hne) hav
  have hbxv : orient2d (S.pt b) (S.pt x) (S.pt v) ≠ 0 :=
    S.orient2d_ne_zero hb hx hv hbx (Ne.symm hne) hbv
  have hnc1 : segmentsCross (S.pt a) (S.pt x) (S.pt b) (S.pt v) = false := by
    rw [← edgesCross_canon S a x b v]
    exact T.non_crossing _ he_ax _ he_bv
  have hnc2 : segmentsCross (S.pt a) (S.pt v) (S.pt b) (S.pt x) = false := by
    rw [← edgesCross_canon S a v b x]
    exact T.non_crossing _ he_av _ he_bx
  exact empty_triangle_same_side_unique (S.pt a) (S.pt b) (S.pt v) (S.pt x)
    h_same_side.1 h_same_side.2 haxv hbxv (h_empty_v hne) (h_empty_x hne) hnc1 hnc2

end ParallelHappyEdge
