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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralUniversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One available measurement of a coordinate carried by a binary state
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

/-- `toss` is given by `a + Real.sin (v i) * b`. -/
def toss (i : Fin p) (a b : ℝ) (v : Params p) : ℝ := a + Real.sin (v i) * b

lemma toss_zero (i : Fin p) (a b : ℝ) : toss i a b 0 = a := by simp [toss]

lemma toss_line (i : Fin p) (a b : ℝ) (v : Params p) :
    HasDerivAt (StopBridge.line v (toss i a b)) (v i * b) 0 := by
  have ht := ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).sin).mul_const b).const_add a
  simp only [zero_mul,Real.cos_zero,one_mul] at ht
  exact ht

lemma toss_value (i : Fin p) (a b : ℝ) (v : Params p) :
    StopFilter.contribution (StopBridge.line v (toss i a b)) =
      if 0 < a then (v i * b)^2/a else 0 := by
  have hn : StopBridge.line v (toss i a b) 0 = a := by rw [StopBridge.line,zero_smul,toss_zero]
  rw [StopFilter.contribution,hn,(toss_line i a b v).deriv]

lemma toss_axes (i : Fin p) {a b : ℝ} (ha : 0 ≤ a + b) (hb : 0 ≤ a - b) :
    ∑ j, StopFilter.contribution (StopBridge.line (axis j) (toss i a b)) ≤ a := by
  rw [Finset.sum_eq_single i]
  · rw [toss_value,show axis i i = 1 by simp [axis],one_mul]
    split
    · exact (div_le_iff₀ (by assumption)).mpr (by nlinarith only [mul_nonneg ha hb])
    · linarith only [ha,hb]
  · intro j _ hj
    simp [toss_value,axis,Ne.symm hj]
  · simp

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
