/-
  ParallelHappyEdge/Counterexample.lean

  Machine-checked disproof of Conjecture 3 (The Parallel-Flip Happy Edge Conjecture
  for Planar Triangulations, da Fonseca, Feschet, & Gerard, SoCG 2026):

    theorem parallel_happy_edge_conjecture_false :
      ∃ (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat),
        ValidParallelPath S T₀ T₁ ℓ ∧
        ∀ k ≤ ℓ, ¬ ∃ p, HappyPreservingParallelPath S T₀ T₁ k p

  Minimized Witness (`witness_minimized_n14_ell8`):
  - `n = 14` integer points in strict general position (`x ∈ [0, 90], y ∈ [0, 82]`),
    convex hull size `h = 7`, `18` happy edges (`11` interior happy edges).
  - Upper bound (`d_p^free(T₀, T₁) ≤ 8`): explicit 8-round parallel flip path
    breaking happy edges `(1, 6)`, `(2, 3)`, and `(9, 11)`, verified inside Lean's
    kernel via `decide` (ZERO `native_decide`).
  - Lower bound (`d_p^happy(T₀, T₁) > 8`, i.e., no happy-preserving path of length
    `k ≤ 8`): certifies `certCNF witnessS witnessT₀ witnessT₁ 8` (`5,027` vars,
    `48,250` clauses) is UNSAT by replaying the trimmed CaDiCaL 3.1.0
    (`--lrat --no-binary --no-factor` + `lrat-trim`) pure-RUP proof
    (`certs/witness_minimized_trimmed.lrat`, `893` core clauses, `837` RUP steps)
    inside Lean's kernel via `cert_lrat_kernel` (`decide +kernel`) and composing
    with `no_happy_path_le_of_unsat`.
  - `#print axioms parallel_happy_edge_conjecture_false` depends ONLY on standard
    Lean axioms (`[propext, Classical.choice, Quot.sound]`) with ZERO `sorryAx`,
    ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`.
-/

import ParallelHappyEdge.Soundness
import ParallelHappyEdge.KernelLRAT

namespace ParallelHappyEdge

/-- 14-point non-convex integer point set in strict general position (`x ∈ [0, 90], y ∈ [0, 82]`). -/
def witnessPts : List Point :=
  [(90, 9), (0, 71), (1, 72), (34, 78), (46, 81), (49, 82), (22, 26), (33, 23), (41, 21), (56, 17), (67, 12), (79, 6), (89, 0), (0, 54)]

def witnessS : PointSet :=
  mkPointSet witnessPts (by decide)

def witnessT0Edges : List Edge :=
  [
   (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
   (0, 9), (0, 10), (0, 11), (0, 12), (1, 2), (1, 6), (1, 13), (2, 3),
   (2, 4), (2, 5), (3, 4), (4, 5), (6, 7), (6, 11), (6, 12), (6, 13),
   (7, 8), (7, 9), (7, 11), (8, 9), (9, 10), (9, 11), (10, 11), (11, 12)
  ]

def witnessT1Edges : List Edge :=
  [
   (0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (0, 9), (0, 10),
   (0, 11), (0, 12), (0, 13), (1, 2), (1, 3), (1, 13), (2, 3), (2, 4),
   (2, 5), (3, 4), (4, 5), (6, 7), (6, 8), (6, 11), (6, 12), (6, 13),
   (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (9, 10), (10, 11), (11, 12)
  ]

def witnessT2Edges : List Edge :=
  [
   (0, 3), (0, 4), (0, 5), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12),
   (0, 13), (1, 2), (1, 3), (1, 4), (1, 13), (2, 4), (2, 5), (3, 4),
   (3, 13), (4, 5), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12),
   (6, 13), (7, 9), (7, 10), (8, 9), (8, 13), (9, 10), (10, 11), (11, 12)
  ]

def witnessT3Edges : List Edge :=
  [
   (0, 4), (0, 5), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (1, 2),
   (1, 3), (1, 4), (1, 5), (1, 13), (2, 5), (3, 4), (3, 13), (4, 5),
   (4, 13), (6, 7), (6, 8), (6, 9), (6, 10), (6, 12), (6, 13), (7, 9),
   (7, 10), (8, 9), (8, 13), (9, 10), (9, 13), (10, 11), (10, 12), (11, 12)
  ]

def witnessT4Edges : List Edge :=
  [
   (0, 4), (0, 5), (0, 9), (0, 10), (0, 11), (0, 12), (1, 2), (1, 3),
   (1, 5), (1, 13), (2, 5), (3, 4), (3, 5), (3, 13), (4, 5), (4, 9),
   (4, 13), (6, 7), (6, 8), (6, 9), (6, 12), (6, 13), (7, 9), (7, 10),
   (7, 12), (8, 9), (8, 13), (9, 10), (9, 13), (10, 11), (10, 12), (11, 12)
  ]

def witnessT5Edges : List Edge :=
  [
   (0, 4), (0, 5), (0, 10), (0, 11), (0, 12), (1, 2), (1, 3), (1, 5),
   (1, 13), (2, 5), (3, 4), (3, 5), (3, 13), (4, 5), (4, 8), (4, 9),
   (4, 10), (4, 13), (6, 7), (6, 8), (6, 9), (6, 12), (6, 13), (7, 9),
   (7, 12), (8, 9), (8, 13), (9, 10), (9, 12), (10, 11), (10, 12), (11, 12)
  ]

def witnessT6Edges : List Edge :=
  [
   (0, 5), (0, 10), (0, 11), (0, 12), (1, 2), (1, 3), (1, 5), (1, 13),
   (2, 5), (3, 4), (3, 5), (3, 8), (3, 13), (4, 5), (4, 8), (4, 9),
   (4, 10), (5, 10), (6, 7), (6, 8), (6, 9), (6, 12), (6, 13), (7, 9),
   (7, 12), (8, 9), (8, 13), (9, 10), (9, 11), (9, 12), (10, 11), (11, 12)
  ]

def witnessT7Edges : List Edge :=
  [
   (0, 5), (0, 11), (0, 12), (1, 2), (1, 3), (1, 5), (1, 8), (1, 13),
   (2, 5), (3, 4), (3, 5), (3, 8), (3, 9), (4, 5), (4, 9), (5, 9),
   (5, 10), (5, 11), (6, 7), (6, 8), (6, 12), (6, 13), (7, 8), (7, 9),
   (7, 12), (8, 9), (8, 13), (9, 10), (9, 11), (9, 12), (10, 11), (11, 12)
  ]

def witnessT8Edges : List Edge :=
  [
   (0, 5), (0, 12), (1, 2), (1, 3), (1, 6), (1, 8), (1, 9), (1, 13),
   (2, 3), (2, 5), (3, 4), (3, 5), (3, 9), (4, 5), (4, 9), (4, 10),
   (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (6, 12), (6, 13), (7, 8),
   (7, 12), (8, 9), (8, 12), (9, 10), (9, 11), (9, 12), (10, 11), (11, 12)
  ]

def witnessT0 : Triangulation witnessS := mkTriangulation witnessS witnessT0Edges (by decide)
def witnessT1 : Triangulation witnessS := mkTriangulation witnessS witnessT1Edges (by decide)
def witnessT2 : Triangulation witnessS := mkTriangulation witnessS witnessT2Edges (by decide)
def witnessT3 : Triangulation witnessS := mkTriangulation witnessS witnessT3Edges (by decide)
def witnessT4 : Triangulation witnessS := mkTriangulation witnessS witnessT4Edges (by decide)
def witnessT5 : Triangulation witnessS := mkTriangulation witnessS witnessT5Edges (by decide)
def witnessT6 : Triangulation witnessS := mkTriangulation witnessS witnessT6Edges (by decide)
def witnessT7 : Triangulation witnessS := mkTriangulation witnessS witnessT7Edges (by decide)
def witnessT8 : Triangulation witnessS := mkTriangulation witnessS witnessT8Edges (by decide)

def witnessStates : List (Triangulation witnessS) :=
  [witnessT0, witnessT1, witnessT2, witnessT3, witnessT4, witnessT5, witnessT6, witnessT7, witnessT8]

def witnessFlips : List (List Flip) :=
  [[⟨0, 2, 1, 3⟩, ⟨0, 7, 6, 8⟩, ⟨1, 6, 0, 13⟩, ⟨9, 11, 7, 10⟩],
   [⟨0, 1, 3, 13⟩, ⟨0, 6, 8, 13⟩, ⟨2, 3, 1, 4⟩, ⟨7, 8, 6, 9⟩, ⟨7, 11, 6, 10⟩],
   [⟨0, 3, 4, 13⟩, ⟨0, 8, 9, 13⟩, ⟨2, 4, 1, 5⟩, ⟨6, 11, 10, 12⟩],
   [⟨0, 13, 4, 9⟩, ⟨1, 4, 3, 5⟩, ⟨6, 10, 7, 12⟩],
   [⟨0, 9, 4, 10⟩, ⟨7, 10, 9, 12⟩, ⟨9, 13, 4, 8⟩],
   [⟨0, 4, 5, 10⟩, ⟨4, 13, 3, 8⟩, ⟨10, 12, 9, 11⟩],
   [⟨0, 10, 5, 11⟩, ⟨3, 13, 1, 8⟩, ⟨4, 8, 3, 9⟩, ⟨4, 10, 5, 9⟩, ⟨6, 9, 7, 8⟩],
   [⟨0, 11, 5, 12⟩, ⟨1, 5, 2, 3⟩, ⟨3, 8, 1, 9⟩, ⟨5, 9, 4, 10⟩, ⟨7, 9, 8, 12⟩, ⟨8, 13, 1, 6⟩]]

/-- Explicit 8-round parallel flip path from `witnessT0` to `witnessT8`
    (verified inside Lean's kernel via `decide`). -/
def witnessFreePath : ParallelFlipPath witnessS witnessT0 witnessT8 8 where
  states := witnessStates
  flips := witnessFlips
  states_len := rfl
  flips_len := rfl
  start_eq := rfl
  end_eq := rfl
  steps_valid := checkSteps_sound (S := witnessS)
    (states := witnessStates) (flips := witnessFlips) rfl (by decide)

theorem witness_valid_free_path : ValidParallelPath witnessS witnessT0 witnessT8 8 :=
  ⟨witnessFreePath⟩

-- Kernel-checked pure-RUP UNSAT refutation of `certCNF witnessS witnessT0 witnessT8 8`
-- (`5,027` vars, `48,250` clauses -> `893` UNSAT-core clauses, `837` RUP steps)
-- from CaDiCaL 3.1.0 (`--lrat --no-binary --no-factor`) + `lrat-trim`.
cert_lrat_kernel witness_cert_unsat (certCNF witnessS witnessT0 witnessT8 8) 5027 "certs/witness_minimized_trimmed.lrat"

/-- Lower bound: no happy-preserving parallel flip path of length `k ≤ 8` exists
    between `witnessT0` and `witnessT8`. -/
theorem witness_no_happy_path_le_8 :
    ∀ k ≤ 8, ¬ ∃ p : ParallelFlipPath witnessS witnessT0 witnessT8 k,
      HappyPreservingParallelPath witnessS witnessT0 witnessT8 k p :=
  no_happy_path_le_of_unsat witness_cert_unsat

/-- **Main Theorem: Disproof of Conjecture 3 (Parallel-Flip Happy Edge Conjecture, SoCG 2026).**
    There exists a finite integer point set `S` in strict general position (`n = 14`),
    two planar triangulations `T₀, T₁` of `S`, and `ℓ = 8` such that `T₀` can be
    reconfigured to `T₁` in `ℓ` parallel flip rounds, yet NO happy-preserving
    parallel flip path of length `k ≤ ℓ` exists. -/
theorem parallel_happy_edge_conjecture_false :
    ∃ (S : PointSet) (T₀ T₁ : Triangulation S) (ℓ : Nat),
      ValidParallelPath S T₀ T₁ ℓ ∧
      ∀ k ≤ ℓ, ¬ ∃ p, HappyPreservingParallelPath S T₀ T₁ k p :=
  ⟨witnessS, witnessT0, witnessT8, 8, witness_valid_free_path, witness_no_happy_path_le_8⟩

#print axioms witness_valid_free_path
#print axioms witness_cert_unsat
#print axioms witness_no_happy_path_le_8
#print axioms parallel_happy_edge_conjecture_false

end ParallelHappyEdge
