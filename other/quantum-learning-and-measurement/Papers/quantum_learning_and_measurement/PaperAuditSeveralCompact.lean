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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralDimension

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compact set of all linear responses below the directional information bound
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

/-- `shell` is given by `{g | ∀ v, g v ^ 2 ≤ 8.982 * F v}`. -/
def shell (F : Params p → ℝ) : Set (Params p →L[ℝ] ℝ) :=
  {g | ∀ v, g v ^ 2 ≤ 8.982 * F v}

/-- `assemble` is given by `∑ i, x i • (ContinuousLinearMap.proj i : Params p →L[ℝ] ℝ)`. -/
def assemble (x : Params p) : Params p →L[ℝ] ℝ :=
  ∑ i, x i • (ContinuousLinearMap.proj i : Params p →L[ℝ] ℝ)

lemma reconstruct (g : Params p →L[ℝ] ℝ) : assemble (fun i => g (axis i)) = g := by
  ext v
  change (ContinuousLinearMap.apply ℝ ℝ v) (assemble _) = _
  rw [assemble,map_sum]
  simp only [map_smul,ContinuousLinearMap.apply_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  simpa only [mul_comm] using decompose v g

theorem compact (F : Params p → ℝ) : IsCompact (shell F) := by
  let r := fun i => √(8.982 * F (axis i))
  have h : Continuous (assemble (p := p)) := by
    unfold assemble
    fun_prop
  have hc : IsClosed (shell F) := by
    unfold shell
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le (by fun_prop) continuous_const
  apply (isCompact_Icc (a := -r) (b := r) |>.image h).of_isClosed_subset hc
  intro g hg
  refine ⟨_,?_,reconstruct g⟩
  have hn (i : Fin p) : |g (axis i)| ≤ r i := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact hg _
  exact ⟨fun i => (abs_le.mp (hn i)).1, fun i => (abs_le.mp (hn i)).2⟩

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
