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

public import Papers.quantum_learning_and_measurement.PaperAuditJointCovariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The score vector is a joint estimate with Fisher covariance
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p : ℕ} {Ω : Type} [Fintype Ω]
/-- Abbreviation for `Fin p → ℝ`. -/
abbrev Params (p : ℕ) := Fin p → ℝ

/-- `axis` is given by `Pi.single i (1:ℝ)`. -/
def axis (i : Fin p) : Params p := Pi.single i (1:ℝ)

lemma decompose (v : Params p) (f : Params p →L[ℝ] ℝ) :
    ∑ i, v i * f (axis i) = f v := by
  have he : ∑ i, v i • axis i = v := by
    ext j
    simp [Finset.sum_apply,axis,Pi.single_apply,mul_ite]
  have hh := congrArg f he
  simpa only [map_sum,map_smul,smul_eq_mul] using hh

variable (R : StopBridge.Reference (Params p) Ω)
/-- `matrix` is given by `Matrix.of fun i j => R.form (axis i) (axis j)`. -/
def matrix : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => R.form (axis i) (axis j)

/-- `components` is given by `R.score (axis i)`. -/
def components (i : Fin p) := R.score (axis i)

lemma row (i : Fin p) (v : Params p) :
    coordinate (matrix R) i v = R.form (axis i) v := by
  simp only [coordinate_apply,mulVec,dotProduct,matrix,Matrix.of_apply,StopBridge.Reference.form,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← decompose v (R.D y),Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma direction (u v : Params p) :
    u ⬝ᵥ matrix R *ᵥ v = R.form u v := by
  change ∑ i, u i * coordinate (matrix R) i v = _
  simp only [row,StopBridge.Reference.form,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← decompose u (R.D y),Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem score_joint :
    Reset.Precision.Joint R.Q (components R) 0 (matrix R) (matrix R) := by
  constructor
  · intro i
    exact R.centered (axis i)
  · intro i v
    have hh := (R.law.smooth v).mean_deriv (components R i)
    rw [row]
    exact hh.congr_deriv (R.directional _ _)
  intro i j
  simp only [components,Pi.zero_apply,sub_zero,matrix,Matrix.of_apply,
    StopBridge.Reference.form,StopBridge.Reference.score]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : R.Q y 0 = 0
  · simp [hy]
  field_simp

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
