/-
  ParallelHappyEdge/KernelLRAT.lean

  Fast, 100% kernel-checked LRAT/RUP certificate verifier (ZERO `native_decide`,
  ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms).

  Two formally proved verification paths (both verified purely inside Lean's kernel
  via `decide +kernel`):

  1. **Fast Binary-Trie Pure-RUP Kernel Checker (`unsat_of_rupTree`):**
     Used automatically for pure-RUP LRAT proofs (such as CaDiCaL `--lrat --no-binary
     --no-factor` proofs with no RAT steps).
     - Loads ONLY the backward-reachable UNSAT core clauses from `cnf` in a single
       linear pass directly into a binary trie `PTree (CNF.Clause Nat)` keyed by
       binary `Pos` (O(log N) constructor-match lookup & insert, zero arithmetic,
       zero `Array` copies in Lean's kernel!).
     - Replays every RUP step using `findUnit` + `checkRupHints` over the tiny
       falsified-literal list (typically 1–5 literals) with a self-contained ~80-line
       soundness proof.
     - Scales effortlessly to 1,000+ core clauses and 1,000+ RUP steps inside Lean's
       kernel in seconds.

  2. **General LRAT Fallback (`checkKernelFast_sound`):**
     Used automatically if a certificate contains `addRat` steps, building on Lean
     core's `Std.Tactic.BVDecide.LRAT.Internal.lratCheckerSound` and
     `LRATCatcher.Kernel.lratCheckerK` with an explicit variable bound.

  All elaboration-time core extraction, backward reachability, and ID renumbering is
  100% untrusted: Lean's kernel checks the resulting proof term directly.
-/

import LRATCatcher.Reflect
import Std.Tactic.BVDecide.LRAT

open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal
open LRATCatcher

namespace ParallelHappyEdge.KernelLRAT

/-! ### 1. Positive binary keys (`Pos`) and O(log N) binary trie (`PTree`) -/

/-- Positive binary key for O(log N) kernel-reducible trie lookup/update
    (pure constructor matching, zero arithmetic during lookup/insert). -/
inductive Pos where
  | xH : Pos
  | xO : Pos → Pos
  | xI : Pos → Pos
  deriving DecidableEq, Repr

/-- Convert a positive `Nat` to `Pos` (used at elaboration time). -/
def Pos.ofNatAux : Nat → Nat → Pos
  | 0, _ => .xH
  | fuel + 1, n =>
    if n ≤ 1 then .xH
    else if n % 2 == 0 then .xO (Pos.ofNatAux fuel (n / 2))
    else .xI (Pos.ofNatAux fuel (n / 2))

def Pos.ofNat (n : Nat) : Pos := Pos.ofNatAux n n

/-- Binary trie keyed by `Pos`. -/
inductive PTree (α : Type) where
  | leaf : PTree α
  | node : Option α → PTree α → PTree α → PTree α

def PTree.get {α : Type} : PTree α → Pos → Option α
  | .leaf, _ => none
  | .node v _ _, .xH => v
  | .node _ l _, .xO p => l.get p
  | .node _ _ r, .xI p => r.get p

def PTree.set {α : Type} : PTree α → Pos → α → PTree α
  | .leaf, .xH, a => .node (some a) .leaf .leaf
  | .leaf, .xO p, a => .node none (PTree.set .leaf p a) .leaf
  | .leaf, .xI p, a => .node none .leaf (PTree.set .leaf p a)
  | .node _ l r, .xH, a => .node (some a) l r
  | .node v l r, .xO p, a => .node v (l.set p a) r
  | .node v l r, .xI p, a => .node v l (r.set p a)

theorem PTree.get_set {α : Type} (t : PTree α) (k k' : Pos) (a : α) :
    (t.set k a).get k' = if k' == k then some a else t.get k' := by
  induction t generalizing k k' with
  | leaf =>
    induction k generalizing k' with
    | xH => cases k' <;> rfl
    | xO p ih =>
      cases k' with
      | xH => rfl
      | xO p' => simpa [PTree.set, PTree.get] using ih p'
      | xI p' => rfl
    | xI p ih =>
      cases k' with
      | xH => rfl
      | xO p' => rfl
      | xI p' => simpa [PTree.set, PTree.get] using ih p'
  | node v l r ihl ihr =>
    cases k with
    | xH => cases k' <;> rfl
    | xO p =>
      cases k' with
      | xH => rfl
      | xO p' => simpa [PTree.set, PTree.get] using ihl p p'
      | xI p' => rfl
    | xI p =>
      cases k' with
      | xH => rfl
      | xO p' => rfl
      | xI p' => simpa [PTree.set, PTree.get] using ihr p p'

/-! ### 2. Fast Binary-Trie Pure-RUP Kernel Checker & Soundness Proof -/

def litEq (a b : Literal Nat) : Bool := a.1 == b.1 && a.2 == b.2

def litIn (l : Literal Nat) : List (Literal Nat) → Bool
  | [] => false
  | x :: xs => litEq x l || litIn l xs

def allLitsIn (falsified : List (Literal Nat)) : List (Literal Nat) → Bool
  | [] => true
  | l :: ls => litIn l falsified && allLitsIn falsified ls

/-- Evaluate clause `D` against currently `falsified` literals:
    - `some none`     : every literal of `D` is falsified (RUP conflict derived!)
    - `some (some u)` : `u` is the unique non-falsified literal (unit propagation!)
    - `none`          : at least two literals are not falsified -/
def findUnit (falsified : List (Literal Nat)) : List (Literal Nat) → Option (Option (Literal Nat))
  | [] => some none
  | l :: ls =>
    if litIn l falsified then findUnit falsified ls
    else if allLitsIn falsified ls then some (some l)
    else none

/-- Check a single RUP derivation given currently `falsified` literals and hint clause IDs. -/
def checkRupHints (t : PTree (CNF.Clause Nat)) (falsified : List (Literal Nat)) : List Pos → Bool
  | [] => false
  | h :: hs =>
    match t.get h with
    | none => false
    | some cl =>
      match findUnit falsified cl with
      | none => false
      | some none => true
      | some (some u) => checkRupHints t ((u.1, !u.2) :: falsified) hs

/-- A single step in a pure-RUP refutation. -/
inductive RupStep where
  | add (id : Pos) (cl : CNF.Clause Nat) (hints : List Pos)
  | empty (hints : List Pos)

/-- Replay a pure-RUP refutation against an initial clause trie `t`. -/
def checkRupProof (t : PTree (CNF.Clause Nat)) : List RupStep → Bool
  | [] => false
  | .empty hints :: _ => checkRupHints t [] hints
  | .add id cl hints :: rest =>
    if checkRupHints t cl hints then
      checkRupProof (t.set id cl) rest
    else false

/-- Load only the clauses at strictly increasing 0-based indices `(idx, key)` from `cls`
    into trie `t` in a single linear pass. -/
def loadSlicedTreeAux (cur : Nat) (t : PTree (CNF.Clause Nat)) :
    List (CNF.Clause Nat) → List (Nat × Pos) → PTree (CNF.Clause Nat)
  | [], _ => t
  | _, [] => t
  | cl :: cls, (idx, key) :: rest =>
    if cur == idx then loadSlicedTreeAux (cur + 1) (t.set key cl) cls rest
    else loadSlicedTreeAux (cur + 1) t cls ((idx, key) :: rest)

/-- All clauses currently stored in `t` evaluate to `true` under `val`. -/
def TreeSat (val : Nat → Bool) (t : PTree (CNF.Clause Nat)) : Prop :=
  ∀ k cl, t.get k = some cl → CNF.Clause.eval val cl = true

/-- Every literal in `fs` evaluates to `false` under `val`. -/
def AllFalsified (val : Nat → Bool) (fs : List (Literal Nat)) : Prop :=
  ∀ l ∈ fs, val l.1 ≠ l.2

theorem treeSat_leaf (val : Nat → Bool) : TreeSat val .leaf := by
  intro k cl h; cases h

theorem treeSat_set {val : Nat → Bool} {t : PTree (CNF.Clause Nat)}
    (ht : TreeSat val t) (k : Pos) {cl : CNF.Clause Nat}
    (hcl : CNF.Clause.eval val cl = true) : TreeSat val (t.set k cl) := by
  intro k' cl' hget
  rw [PTree.get_set] at hget
  split at hget
  · cases hget; exact hcl
  · exact ht k' cl' hget

theorem treeSat_loadSlicedTreeAux {val : Nat → Bool} (cur : Nat)
    (t : PTree (CNF.Clause Nat)) (cls : List (CNF.Clause Nat)) (idxs : List (Nat × Pos))
    (ht : TreeSat val t) (hcls : ∀ cl ∈ cls, CNF.Clause.eval val cl = true) :
    TreeSat val (loadSlicedTreeAux cur t cls idxs) := by
  induction cls generalizing cur t idxs with
  | nil => cases idxs <;> exact ht
  | cons cl rest ih =>
    cases idxs with
    | nil => exact ht
    | cons p pidxs =>
      rcases p with ⟨idx, key⟩
      unfold loadSlicedTreeAux
      split
      · exact ih (cur + 1) (t.set key cl) pidxs
          (treeSat_set ht key (hcls cl List.mem_cons_self))
          (fun c hc => hcls c (List.mem_cons_of_mem cl hc))
      · exact ih (cur + 1) t ((idx, key) :: pidxs) ht
          (fun c hc => hcls c (List.mem_cons_of_mem cl hc))

theorem falsified_of_litIn {val : Nat → Bool} {fs : List (Literal Nat)} {l : Literal Nat}
    (hfs : AllFalsified val fs) (hin : litIn l fs = true) : val l.1 ≠ l.2 := by
  induction fs with
  | nil => cases hin
  | cons x xs ih =>
    unfold litIn at hin
    simp only [Bool.or_eq_true] at hin
    rcases hin with heq | hrest
    · unfold litEq at heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hx := hfs x List.mem_cons_self
      rw [← heq.1, ← heq.2]
      exact hx
    · exact ih (fun y hy => hfs y (List.mem_cons_of_mem x hy)) hrest

theorem falsified_of_allLitsIn {val : Nat → Bool} {fs D : List (Literal Nat)}
    (hfs : AllFalsified val fs) (hall : allLitsIn fs D = true) :
    ∀ l ∈ D, val l.1 ≠ l.2 := by
  induction D with
  | nil => intro l hl; cases hl
  | cons d ds ih =>
    unfold allLitsIn at hall
    simp only [Bool.and_eq_true] at hall
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact falsified_of_litIn hfs hall.1
    · exact ih hall.2 l hl'

theorem findUnit_sound {val : Nat → Bool} {fs D : List (Literal Nat)}
    (hfs : AllFalsified val fs) (hD : CNF.Clause.eval val D = true) :
    (findUnit fs D = some none → False) ∧
    (∀ u, findUnit fs D = some (some u) → val u.1 = u.2) := by
  induction D with
  | nil =>
    simp [CNF.Clause.eval] at hD
  | cons l ls ih =>
    simp only [CNF.Clause.eval, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hD
    unfold findUnit
    split
    · rename_i hlin
      have hl_false : val l.1 ≠ l.2 := falsified_of_litIn hfs hlin
      rcases hD with hl_true | hls_true
      · exact absurd hl_true hl_false
      · exact ih hls_true
    · split
      · rename_i _ hall
        constructor
        · intro h; cases h
        · intro u hu
          have hueq : l = u := Option.some.inj (Option.some.inj hu)
          subst hueq
          rcases hD with hl_true | hls_true
          · exact hl_true
          · exfalso
            rw [List.any_eq_true] at hls_true
            obtain ⟨l', hl'mem, hl'sat⟩ := hls_true
            exact falsified_of_allLitsIn hfs hall l' hl'mem (beq_iff_eq.mp hl'sat)
      · constructor
        · intro h; cases h
        · intro u h; cases h

theorem checkRupHints_sound {val : Nat → Bool} {t : PTree (CNF.Clause Nat)}
    (ht : TreeSat val t) :
    ∀ {fs : List (Literal Nat)} {hs : List Pos},
      AllFalsified val fs → checkRupHints t fs hs = true → False := by
  intro fs hs
  induction hs generalizing fs with
  | nil => intro _ h; cases h
  | cons h rest ih =>
    intro hfs hchk
    unfold checkRupHints at hchk
    cases hget : t.get h with
    | none => rw [hget] at hchk; cases hchk
    | some cl =>
      rw [hget] at hchk
      dsimp only at hchk
      have hcl_sat : CNF.Clause.eval val cl = true := ht h cl hget
      have hfu := findUnit_sound hfs hcl_sat
      cases hres : findUnit fs cl with
      | none => rw [hres] at hchk; cases hchk
      | some opt =>
        rw [hres] at hchk
        cases opt with
        | none => exact hfu.1 hres
        | some u =>
          dsimp only at hchk
          have hu_true : val u.1 = u.2 := hfu.2 u hres
          have hfs' : AllFalsified val ((u.1, !u.2) :: fs) := by
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hl'
            · simp [hu_true]
            · exact hfs l hl'
          exact ih hfs' hchk

theorem rupStep_clause_sat {val : Nat → Bool} {t : PTree (CNF.Clause Nat)}
    (ht : TreeSat val t) {cl : CNF.Clause Nat} {hints : List Pos}
    (hchk : checkRupHints t cl hints = true) :
    CNF.Clause.eval val cl = true := by
  cases hev : CNF.Clause.eval val cl
  · exfalso
    have hfs : AllFalsified val cl := by
      intro l hl heq
      have htrue : CNF.Clause.eval val cl = true := by
        unfold CNF.Clause.eval
        rw [List.any_eq_true]
        exact ⟨l, hl, beq_iff_eq.mpr heq⟩
      rw [hev] at htrue
      cases htrue
    exact checkRupHints_sound ht hfs hchk
  · rfl

theorem checkRupProof_sound {val : Nat → Bool} :
    ∀ {t : PTree (CNF.Clause Nat)} {steps : List RupStep},
      TreeSat val t → checkRupProof t steps = true → False := by
  intro t steps
  induction steps generalizing t with
  | nil => intro _ h; cases h
  | cons step rest ih =>
    intro ht hchk
    cases step with
    | empty hints =>
      unfold checkRupProof at hchk
      exact checkRupHints_sound ht (fun _ hl => by cases hl) hchk
    | add id cl hints =>
      unfold checkRupProof at hchk
      split at hchk
      · rename_i hrup
        have hcl_sat := rupStep_clause_sat ht hrup
        exact ih (treeSat_set ht id hcl_sat) hchk
      · cases hchk

/-- Main Binary-Trie Pure-RUP Soundness Theorem:
    if `checkRupProof` succeeds on any sliced subset of clauses of `cnf`,
    then `cnf.Unsat` holds inside Lean's kernel! -/
theorem unsat_of_rupTree (cnf : CNF Nat) (idxs : List (Nat × Pos)) (steps : List RupStep)
    (h : checkRupProof (loadSlicedTreeAux 0 .leaf cnf.clauses.toList idxs) steps = true) :
    cnf.Unsat := by
  intro val
  cases hev : cnf.eval val
  · rfl
  · exfalso
    have hcls : ∀ cl ∈ cnf.clauses.toList, CNF.Clause.eval val cl = true := by
      rw [CNF.eval, Array.all_eq_true'] at hev
      intro cl hcl
      exact hev cl (Array.mem_def.mpr hcl)
    have ht := treeSat_loadSlicedTreeAux 0 .leaf cnf.clauses.toList idxs (treeSat_leaf val) hcls
    exact checkRupProof_sound ht h

/-! ### 3. General LRAT Fallback (supports RAT steps via Lean core's `lratCheckerSound`) -/

def liftFunB (bound : Nat) (v : Nat) : PosFin (bound + 2) :=
  if h : v < bound then ⟨v + 1, by omega⟩
  else ⟨bound + 1, by omega⟩

def liftKB (bound : Nat) (cnf : CNF Nat) : CNF (PosFin (bound + 2)) :=
  ⟨(cnf.clauses.toList.map (CNF.Clause.relabel (liftFunB bound))).toArray⟩

def allVarsBelow (bound : Nat) (cnf : CNF Nat) : Bool :=
  cnf.clauses.toList.all fun cl => cl.all fun l => l.1 < bound

theorem unsat_of_liftKB_unsat (bound : Nat) (cnf : CNF Nat)
    (hall : allVarsBelow bound cnf = true) :
    (liftKB bound cnf).Unsat → cnf.Unsat := by
  intro h val
  let val' : PosFin (bound + 2) → Bool := fun x => val (x.1 - 1)
  have hfalse := h val'
  unfold allVarsBelow at hall
  simp only [List.all_eq_true, decide_eq_true_eq] at hall
  have heq : (liftKB bound cnf).eval val' = cnf.eval val := by
    simp only [liftKB, CNF.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [Array.all_eq_true', List.mem_toArray, List.mem_map]
    constructor
    · intro h' cl hcl
      have hcl_list : cl ∈ cnf.clauses.toList := Array.mem_def.mp hcl
      have hre := h' (CNF.Clause.relabel (liftFunB bound) cl) ⟨cl, hcl_list, rfl⟩
      simp only [CNF.Clause.eval, CNF.Clause.relabel, List.any_map, List.any_eq_true,
        Function.comp] at hre ⊢
      obtain ⟨lit, hlit, hsat⟩ := hre
      have hlt : lit.1 < bound := hall cl hcl_list lit hlit
      simp only [liftFunB, hlt, reduceDIte, val', Nat.add_sub_cancel] at hsat
      exact ⟨lit, hlit, hsat⟩
    · rintro h' cl' ⟨cl, hcl_list, rfl⟩
      have hev := h' cl (Array.mem_def.mpr hcl_list)
      simp only [CNF.Clause.eval, CNF.Clause.relabel, List.any_map, List.any_eq_true,
        Function.comp] at hev ⊢
      obtain ⟨lit, hlit, hsat⟩ := hev
      have hlt : lit.1 < bound := hall cl hcl_list lit hlit
      refine ⟨lit, hlit, ?_⟩
      simp only [liftFunB, hlt, reduceDIte, val', Nat.add_sub_cancel]
      exact hsat
  rw [← heq]
  exact hfalse

def convertKB (bound : Nat) (cnf : CNF Nat) : DefaultFormula (bound + 2) :=
  DefaultFormula.ofArray (none :: convertClausesK (liftKB bound cnf).clauses.toList).toArray

theorem unsat_of_convertKB_unsat (bound : Nat) (cnf : CNF Nat)
    (hall : allVarsBelow bound cnf = true) :
    Unsatisfiable (PosFin (bound + 2)) (convertKB bound cnf) → cnf.Unsat := by
  intro h1
  apply unsat_of_liftKB_unsat bound cnf hall
  intro assignment
  replace h1 := (unsat_of_cons_none_unsat _ h1) assignment
  apply eq_false_of_ne_true
  intro h2
  apply h1
  simp only [Formula.formulaEntails_def, List.all_eq_true, decide_eq_true_eq]
  intro lratClause hlclause
  simp only [Formula.toList, DefaultFormula.toList, DefaultFormula.ofArray,
    List.toList_toArray, List.map_nil, List.append_nil, convertClausesK,
    List.filterMap_filterMap, List.mem_filterMap] at hlclause
  rcases hlclause with ⟨reflectClause, hrclause1, hrclause2⟩
  have hmk : mkClauseK reflectClause = some lratClause := by
    cases hcase : mkClauseK reflectClause <;> simp_all
  simp only [CNF.eval, Array.all_eq_true'] at h2
  have heval := h2 reflectClause (by simpa using hrclause1)
  simp only [CNF.Clause.eval, List.any_eq_true] at heval
  rcases heval with ⟨lit, hlit1, hlit2⟩
  simp only [(· ⊨ ·), Clause.eval, List.any_eq_true, decide_eq_true_eq]
  refine ⟨lit, ?_, by simp_all⟩
  simp only [Clause.toList, DefaultClause.toList, mkClauseK_clause hmk]
  exact List.mem_eraseDups.mpr hlit1

def checkKernelFast (bound : Nat) (cnf : CNF Nat) (proof : List IntAction) : Bool :=
  if !allVarsBelow bound cnf then false
  else
    let actions := proof.filterMap (intActionToDCAK (bound + 2))
    let actions := actions.filter (fun a =>
      match a with
      | .addRat _ c pivot _ _ => c.contains pivot
      | _ => true)
    lratCheckerK (convertKB bound cnf) actions == .success

theorem checkKernelFast_sound (bound : Nat) (cnf : CNF Nat) (proof : List IntAction)
    (h : checkKernelFast bound cnf proof = true) : cnf.Unsat := by
  unfold checkKernelFast at h
  split at h
  · cases h
  · rename_i hnot
    have hall : allVarsBelow bound cnf = true := by
      cases hc : allVarsBelow bound cnf
      · exfalso; exact hnot (by simp [hc])
      · rfl
    apply unsat_of_convertKB_unsat bound cnf hall
    have hsucc : lratChecker (convertKB bound cnf)
        ((proof.filterMap (intActionToDCAK (bound + 2))).filter fun a =>
          match a with
          | .addRat _ c pivot _ _ => c.contains pivot
          | _ => true) = .success := by
      rw [← lratCheckerK_eq]
      exact beq_iff_eq.mp h
    apply lratCheckerSound _
      (DefaultFormula.readyForRupAdd_ofArray _)
      (DefaultFormula.readyForRatAdd_ofArray _) _ ?_ hsucc
    intro a ha
    have hfil := (List.mem_filter.mp ha).2
    cases a with
    | addEmpty id rupHints => trivial
    | addRup id c rupHints => trivial
    | del ids => trivial
    | addRat id c pivot rupHints ratHints =>
      simp only [WellFormedAction]
      rw [Clause.limplies_iff_mem]
      exact (DefaultClause.contains_iff c pivot).mp (by simpa using hfil)

/-! ### 4. Elaboration-time untrusted proof trimmer & `cert_lrat_kernel` command -/

section Elab
open Lean Elab Command

private local instance : Quote Int where
  quote
    | .ofNat n => Syntax.mkCApp ``Int.ofNat #[quote n]
    | .negSucc n => Syntax.mkCApp ``Int.negSucc #[quote n]

private local instance : Quote IntAction where
  quote
    | .addEmpty id rup => Syntax.mkCApp ``Action.addEmpty #[quote id, quote rup]
    | .addRup id c rup => Syntax.mkCApp ``Action.addRup #[quote id, quote c, quote rup]
    | .addRat id c p rup rat =>
        Syntax.mkCApp ``Action.addRat #[quote id, quote c, quote p, quote rup, quote rat]
    | .del ids => Syntax.mkCApp ``Action.del #[quote ids]

private def quotePos : Pos → Term
  | .xH => Syntax.mkCApp ``Pos.xH #[]
  | .xO p => Syntax.mkCApp ``Pos.xO #[quotePos p]
  | .xI p => Syntax.mkCApp ``Pos.xI #[quotePos p]

private local instance : Quote Pos where
  quote := quotePos

private local instance : Quote RupStep where
  quote
    | .add id cl hints => Syntax.mkCApp ``RupStep.add #[quote id, quote cl, quote hints]
    | .empty hints => Syntax.mkCApp ``RupStep.empty #[quote hints]

/-- Untrusted elaboration-time core extractor & binary-key renumberer for pure-RUP LRAT proofs.
    Returns `(sortedZeroBasedIdxsWithPosKeys, rupSteps)`.
    If any `addRat` step is present, returns `none` so the caller uses the general LRAT path. -/
private def extractRupTree (proof : Array IntAction) :
    Option (List (Nat × Pos) × List RupStep) := Id.run do
  for a in proof do
    match a with
    | .addRat .. => return none
    | _ => pure ()
  let mut emptyAct : Option (Nat × Array Nat) := none
  let mut addMap : Std.HashMap Nat (Array Int × Array Nat) := {}
  for a in proof do
    match a with
    | .addRup id c rup =>
      addMap := addMap.insert id (c, rup)
    | .addEmpty id rup =>
      emptyAct := some (id, rup)
      break
    | _ => pure ()
  let some (emptyId, emptyRup) := emptyAct | return none
  -- Backward reachability from `emptyRup`.
  let mut neededDerived : Std.HashSet Nat := {}
  let mut neededOrig : Std.HashSet Nat := {}
  let mut worklist : Array Nat := emptyRup
  while !worklist.isEmpty do
    let id := worklist.back!
    worklist := worklist.pop
    if let some (_, rup) := addMap[id]? then
      if !neededDerived.contains id then
        neededDerived := neededDerived.insert id
        for h in rup do
          worklist := worklist.push h
    else
      if id > 0 then
        neededOrig := neededOrig.insert id
  -- Sort used original 1-based clause IDs ascending and assign dense Pos keys 1..k.
  let origSorted := neededOrig.toArray.qsort (· < ·)
  let mut idMap : Std.HashMap Nat Pos := {}
  let mut nextId : Nat := 1
  let mut origPairs : Array (Nat × Pos) := #[]
  for origId in origSorted do
    let key := Pos.ofNat nextId
    idMap := idMap.insert origId key
    origPairs := origPairs.push (origId - 1, key)
    nextId := nextId + 1
  -- Emit needed derived RUP steps in topological order with dense Pos keys.
  let mut steps : Array RupStep := #[]
  for a in proof do
    match a with
    | .addRup id c rup =>
      if neededDerived.contains id then
        let key := Pos.ofNat nextId
        nextId := nextId + 1
        idMap := idMap.insert id key
        let cl : CNF.Clause Nat := (c.map LRATCatcher.dimacsLit).toList
        let hints : List Pos := (rup.map fun h => idMap.getD h .xH).toList
        steps := steps.push (.add key cl hints)
    | .addEmpty id rup =>
      if id == emptyId then
        let hints : List Pos := (rup.map fun h => idMap.getD h .xH).toList
        steps := steps.push (.empty hints)
        break
    | _ => pure ()
  return some (origPairs.toList, steps.toList)

/-- `cert_lrat_kernel name (cnfTerm) bound "path/to/proof.lrat"`:
    Proves `name : Std.Sat.CNF.Unsat (cnfTerm : Std.Sat.CNF Nat)` inside Lean's kernel
    (`decide +kernel`, ZERO `native_decide`, ZERO custom axioms).
    For pure-RUP LRAT proofs, automatically extracts the minimal UNSAT core into an
    O(log N) binary trie and verifies all RUP steps inside Lean's kernel. -/
elab "cert_lrat_kernel " n:ident ppSpace "(" cnfTerm:term ")" ppSpace bound:num ppSpace lratFile:str : command => do
  let (_, proof) ← LRATCatcher.loadLrat "cert_lrat_kernel" lratFile
  match extractRupTree proof with
  | some (idxPairs, steps) =>
    let idxTerm := quote idxPairs
    let stepsTerm := quote steps
    elabCommand (← `(command|
      set_option maxRecDepth 1000000 in
      set_option maxHeartbeats 0 in
      theorem $n : Std.Sat.CNF.Unsat ($cnfTerm : Std.Sat.CNF Nat) :=
        ParallelHappyEdge.KernelLRAT.unsat_of_rupTree
          $cnfTerm $idxTerm $stepsTerm (by decide +kernel)))
  | none =>
    let actTerm := quote proof.toList
    elabCommand (← `(command|
      set_option maxRecDepth 1000000 in
      set_option maxHeartbeats 0 in
      theorem $n : Std.Sat.CNF.Unsat ($cnfTerm : Std.Sat.CNF Nat) :=
        ParallelHappyEdge.KernelLRAT.checkKernelFast_sound
          $bound $cnfTerm $actTerm (by decide +kernel)))

end Elab

end ParallelHappyEdge.KernelLRAT
