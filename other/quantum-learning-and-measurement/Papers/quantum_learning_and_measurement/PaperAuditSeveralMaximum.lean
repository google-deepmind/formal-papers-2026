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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralCeiling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# No entangled measurement extracts more than the best specialist coordinate
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ} {A : Fin p → Type} [∀ i, Fintype (A i)]
    {H : ∀ i, A i → Mat (entries i)}

lemma toss_estimate (i : Fin p) {a b m : ℝ} (ha : 0 ≤ a + b) (hb : 0 ≤ a - b)
    (v : Params p) (hm : (v i) ^ 2 ≤ m) :
    StopFilter.contribution (StopBridge.line v (toss i a b)) ≤ m * a := by
  have hx : 0 ≤ a := by linarith
  have hn : 0 ≤ m := (sq_nonneg _).trans hm
  rw [toss_value]
  split
  · rw [div_le_iff₀ (by assumption),mul_pow,mul_assoc]
    exact mul_le_mul hm (by nlinarith only [mul_nonneg ha hb]) (sq_nonneg _) hn
  exact mul_nonneg hn hx

theorem greatest (h : Test sensors bitSpace H) (v : Params p) {m : ℝ}
    (hm : ∀ i, (v i) ^ 2 ≤ m) : worth H v ≤ m := by
  have he : ∑ i, ∑ y, bitsLaw H ⟨i,y⟩ 0 = 1 :=
    h.law_total (f := fun _ => source 0) (t := 0) (source_proc 0)
  unfold worth StopFilter.information
  rw [Fintype.sum_sigma,← mul_one m,← he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  change StopFilter.contribution (StopBridge.line v (bitsLaw H ⟨i,y⟩)) ≤ _
  rw [sensor_law,toss_zero]
  exact toss_estimate i (effect_sign i _ (h.positive i y)).1
    (effect_sign i _ (h.positive i y)).2 v (hm i)

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
