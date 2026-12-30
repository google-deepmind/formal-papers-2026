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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Half total variation in trace norm
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

variable (P Q : State Ω I)

/-- `variations` is given by `insert 0 {d | ∃ (J : Type) (_ : Fintype J) (B : Split Ω J), d =
B.variation P Q}`. -/
def variations : Set ℝ :=
  insert 0 {d | ∃ (J : Type) (_ : Fintype J) (B : Split Ω J), d = B.variation P Q}

/-- `half` is given by `sSup (variations P Q)`. -/
def half := sSup (variations P Q)

theorem bounded (he : P.total = Q.total) : BddAbove (variations P Q) := by
  refine ⟨P.total,?_⟩
  rintro _ (rfl | ⟨J,hJ,B,rfl⟩)
  · exact P.weight_pos MeasurableSet.univ
  exact B.bounded P Q he

theorem nonneg (he : P.total = Q.total) : 0 ≤ half P Q :=
  le_csSup (Cq.bounded P Q he) (Set.mem_insert _ _)

theorem Split.le_half (he : P.total = Q.total) (B : Split Ω J) :
    B.variation P Q ≤ half P Q :=
  le_csSup (Cq.bounded P Q he) (Or.inr ⟨J,inferInstance,B,rfl⟩)

theorem Test.le_half (he : P.total = Q.total) (D : Test Ω I J) :
    |D.value P - D.value Q| ≤ half P Q :=
  (D.absolute P Q he).trans (D.split.le_half P Q he)

theorem half_le {d : ℝ} (he : P.total = Q.total) (hd : 0 ≤ d)
    (h : ∀ (J : Type) (_ : Fintype J) (D : Test Ω I J), |D.value P - D.value Q| ≤ d) :
    half P Q ≤ d := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨J,hJ,B,rfl⟩)
  · exact hd
  obtain ⟨D,_,hD⟩ := B.full P Q he
  exact hD.symm.trans_le (h _ hJ D)

theorem point_variation (B : Split Ω J) (ω : Ω) {A C : Mat I} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    B.variation (State.point ω A ha) (State.point ω C hc) = traceNorm (A-C)/2 := by
  rw [Split.variation,sum_eq_single (B.label ω)]
  · rw [State.point,State.point,VectorMeasure.dirac_apply_of_mem (B.cell_measurable _)
      (show ω ∈ B.cell (B.label ω) from rfl),VectorMeasure.dirac_apply_of_mem (B.cell_measurable _)
      (show ω ∈ B.cell (B.label ω) from rfl)]
  · intro j _ hj
    rw [State.point,State.point,VectorMeasure.dirac_apply_of_notMem
      (show ω ∉ B.cell j from Ne.symm hj),VectorMeasure.dirac_apply_of_notMem
      (show ω ∉ B.cell j from Ne.symm hj),sub_zero]
    simp [traceNorm]
  exact fun h => False.elim (h (mem_univ _))

theorem point_half (ω : Ω) {A C : Mat I} (ha : 0 ≤ A) (hc : 0 ≤ C) (he : A.trace = C.trace) :
    half (State.point ω A ha) (State.point ω C hc) = traceNorm (A-C)/2 := by
  apply le_antisymm
  · refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨J,hJ,B,rfl⟩)
    · exact div_nonneg (Block.Lower.traceNorm_nonneg _) (by norm_num)
    exact (point_variation B ω ha hc).le
  let B : Split Ω Unit := ⟨fun _ => (),fun j => by cases j; simp⟩
  rw [← point_variation B ω ha hc]
  exact B.le_half _ _ (by rw [State.point_total,State.point_total,he])


end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
