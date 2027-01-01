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

public import Papers.quantum_learning_and_measurement.LearnBridgeChoiBlocks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Faithfulness of the input trace after summing output blocks
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi

variable {A : Op (Register ι H)}

theorem kraus_faithful (h : kraus A = 0) : A = 0 := by
  have he (i : ι) : amplitude A i = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change row i (kraus A x) = _
    rw [h]
    exact map_zero (row i)
  have hz : A.adjoint = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    have hf := congrArg ContinuousLinearMap.adjoint (he i)
    rw [amplitude,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      map_zero] at hf
    exact DFunLike.congr_fun hf x
  exact ContinuousLinearMap.adjoint.injective (hz.trans (map_zero _).symm)

variable [FiniteDimensional ℂ H]

/-- `trace` is given by `∑ i, state (stdOrthonormalBasis ℂ H i)`. -/
def trace : Op H →L[ℝ] ℝ :=
  ∑ i, state (stdOrthonormalBasis ℂ H i)

omit [CompleteSpace H] in
theorem trace_one : trace (1:Op H) = Module.finrank ℂ H := by
  rw [trace,sum_apply]
  simp [state_one]

theorem trace_effect [CompleteSpace G] (B : H →L[ℂ] G) :
    trace (effect B) = ∑ i, ‖B (stdOrthonormalBasis ℂ H i)‖^2 := by
  rw [trace,sum_apply]
  simp_rw [state_effect]

theorem trace_pos (h : 0 ≤ A) : 0 ≤ trace (sumBlocks (H := H) ι A) := by
  rw [← sqrt_effect h,← stack_effect,trace_effect]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem trace_zero (h : 0 ≤ A) (hz : trace (sumBlocks (H := H) ι A) = 0) :
    A = 0 := by
  rw [← sqrt_effect h,← stack_effect,trace_effect] at hz
  have hh := (Detector.opNorm_trace (stdOrthonormalBasis ℂ H) (kraus (CFC.sqrt A))).trans_eq hz
  have he : kraus (CFC.sqrt A) = 0 :=
    norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  rw [← sqrt_effect h,kraus_faithful he]
  simp [effect]


end Choi
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
