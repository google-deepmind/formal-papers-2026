/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ResetBridgePriorConfidence

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

open Finset
variable {k : ℕ}

/-- Fields of `Criterion` for the companion construction: `gap`, `symm`, `triangle`, `cont`,
`choi`. -/
structure Criterion (D : Type) [Fintype D] [DecidableEq D] where
  /-- `Criterion.gap` has type `Mat D → Mat D → ℝ`. -/
  gap : Mat D → Mat D → ℝ
  /-- `Criterion.symm` has type `∀ X Y, gap X Y = gap Y X`. -/
  symm : ∀ X Y, gap X Y = gap Y X
  /-- `Criterion.triangle` has type `∀ X Y Z, gap X Z ≤ gap X Y + gap Y Z`. -/
  triangle : ∀ X Y Z, gap X Z ≤ gap X Y + gap Y Z
  /-- `Criterion.cont` has type `∀ X, Continuous (gap X)`. -/
  cont : ∀ X, Continuous (gap X)
  /-- `Criterion.choi` in the companion construction. -/
  choi : ∀ X Y, IsSelfAdjoint (X - Y) →
    traceNorm (X - Y) ≤ 2 * Fintype.card D * gap X Y

namespace Criterion
variable (C : Criterion D) (Y : Ω → Mat D)

/-- `candidate` is given by `(∃ i, Y (w i) = M) ∧ ∃ S : Finset (Fin k), k < 2 * S.card ∧ ∀ j ∈ S,
C.gap M (Y (w j)) ≤ 2 * ε`. -/
def candidate (ε : ℝ) (w : Fin k → Ω) (M : Mat D) : Prop :=
  (∃ i, Y (w i) = M) ∧ ∃ S : Finset (Fin k), k < 2 * S.card ∧
    ∀ j ∈ S, C.gap M (Y (w j)) ≤ 2 * ε

/-- `pick` has type `Mat D` in the companion construction. -/
def pick (ε : ℝ) (w : Fin k → Ω) : Mat D := by
  classical
  exact if h : ∃ M, C.candidate Y ε w M then h.choose else 0

private theorem overlap (S T : Finset (Fin k)) (hs : k < 2 * S.card) (ht : k < 2 * T.card) :
    ∃ j ∈ S, j ∈ T := by
  have hu := card_union_add_card_inter S T
  have hb := card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at hb
  have hp : 0 < (S ∩ T).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  exact ⟨j,mem_inter.mp hj⟩

omit [Fintype Ω] in
theorem majority {S : Finset Ω} {X : Mat D} (hs : ∀ y ∈ S, C.gap X (Y y) ≤ ε)
    {w : Fin k → Ω} (hw : k < 2 * (votes S w).card) :
    C.gap X (C.pick Y ε w) ≤ 3*ε := by
  have hg (j : Fin k) (hj : j ∈ votes S w) : C.gap X (Y (w j)) ≤ ε := by
    classical
    exact hs _ (mem_filter.mp hj).2
  obtain ⟨j,hj,_⟩ := overlap _ _ hw hw
  have he : ∃ M, C.candidate Y ε w M := by
    refine ⟨Y (w j),⟨j,rfl⟩,votes S w,hw,?_⟩
    intro i hi
    refine (C.triangle _ X _).trans ?_
    rw [C.symm _ X]
    linarith only [hg _ hj,hg _ hi]
  have hc : C.candidate Y ε w (C.pick Y ε w) := by
    unfold pick
    rw [dite_eq_left he]
    exact he.choose_spec
  obtain ⟨T,ht,hv⟩ := hc.2
  obtain ⟨i,hi,hit⟩ := overlap _ _ hw ht
  refine (C.triangle _ (Y (w i)) _).trans ?_
  rw [C.symm _ (C.pick Y ε w)]
  linarith only [hg _ hi,hv _ hit]
end Criterion

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
