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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqTests

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact Helstrom advantage after a finite partition including zero-weight cells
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

theorem difference (hs : MeasurableSet s) : IsSelfAdjoint (P.op s - Q.op s) :=
  (P.positive _ hs).isSelfAdjoint.sub (Q.positive _ hs).isSelfAdjoint

namespace Split
variable (B : Split Ω J)

theorem sum_advantage :
    ∑ j, Density.advantage (P.op (B.cell j) - Q.op (B.cell j)) =
      B.variation P Q + (P.total - Q.total)/2 := by
  simp only [Density.advantage,Matrix.trace_sub,Complex.sub_re,add_div,variation,sum_add_distrib]
  rw [← B.sum_weight P,← B.sum_weight Q,← sum_sub_distrib]
  simp only [← sum_div]
  rfl

theorem attained :
    ∃ D : Test Ω I J, D.split = B ∧
      D.value P - D.value Q = B.variation P Q + (P.total - Q.total)/2 := by
  choose A h hA using fun j => Density.advantage_attained (difference P Q (B.cell_measurable j))
  let D : Test Ω I J :=
    ⟨B,A,fun j => (h j).nonneg,fun j => sub_nonneg.mp (h j).one_sub_nonneg⟩
  refine ⟨D,rfl,?_⟩
  rw [Test.value,Test.value,← sum_sub_distrib,← B.sum_advantage P Q]
  refine sum_congr rfl fun j _ => ?_
  exact (pair_sub (A j) _ _).symm.trans (hA j)

theorem full (he : P.total = Q.total) :
    ∃ D : Test Ω I J, D.split = B ∧ |D.value P - D.value Q| = B.variation P Q := by
  obtain ⟨D,rfl,h⟩ := B.attained P Q
  rw [he,sub_self,zero_div,add_zero] at h
  refine ⟨D,rfl,?_⟩
  rw [h,abs_of_nonneg]
  exact sum_nonneg fun _ _ => div_nonneg (Block.Lower.traceNorm_nonneg _) (by norm_num)

theorem bounded (he : P.total = Q.total) : B.variation P Q ≤ P.total := by
  obtain ⟨D,_,h⟩ := B.attained P Q
  rw [he,sub_self,zero_div,add_zero] at h
  exact h.symm.trans_le ((sub_le_self _ (D.nonneg Q)).trans (D.bound P))

end Split

namespace Test
variable (D : Test Ω I J)

theorem comparison :
    D.value P - D.value Q ≤ D.split.variation P Q + (P.total - Q.total)/2 := by
  rw [value,value,← sum_sub_distrib,← D.split.sum_advantage]
  refine sum_le_sum fun j _ => ?_
  change Block.Lower.pair _ _ - Block.Lower.pair _ _ ≤ _
  rw [← pair_sub]
  exact Density.advantage_le (difference P Q (D.split.cell_measurable j)) (D.lo j) (D.hi j)

theorem absolute (he : P.total = Q.total) :
    |D.value P - D.value Q| ≤ D.split.variation P Q := by
  have h := D.comparison P Q
  have k := D.other.comparison P Q
  rw [complementary,complementary,show D.other.split = D.split from rfl] at k
  exact abs_le.mpr ⟨by linarith only [he,k],by linarith only [he,h]⟩


end Test
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
