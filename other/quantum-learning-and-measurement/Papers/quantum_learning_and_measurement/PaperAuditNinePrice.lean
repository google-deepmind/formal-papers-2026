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

public import Papers.quantum_learning_and_measurement.PaperAuditNineRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform bound for every allowed word
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


/-- `priced` is given by `∀ β T κ : ℝ, 0 ≤ β → 0 < T → 0 ≤ κ → covers l β T κ → K + β*y ≤
(9/8)^2/(4*(499/500))*(1+1/T) + (κ-1)*D + (9/8)/l*phi y`. -/
def priced (l y K D : ℝ) : Prop :=
  ∀ β T κ : ℝ, 0 ≤ β → 0 < T → 0 ≤ κ → covers l β T κ →
    K + β*y ≤ (9/8)^2/(4*(499/500))*(1+1/T) + (κ-1)*D + (9/8)/l*phi y

lemma spend {l y K D α β T κ a b : ℝ} (h : priced l y K D)
    (hr : covers l β T κ ∧ lineCap l α β a b)
    (hβ : 0 ≤ β) (ht : 0 < T) (hk : 0 ≤ κ) (ha : a ≤ y) (hb : y ≤ b) :
    K ≤ (9/8)^2/(4*(499/500))*(1+1/T) + (κ-1)*D + α := by
  linarith only [h _ _ _ hβ ht hk hr.1, hr.2 y ha hb]

lemma loss_of_square {l v : ℝ} (hv : 0 ≤ v) (he : v ^ 2 = 1 - l ^ 2) :
    loss l = 1-v := by rw [loss,← he,Real.sqrt_sq hv]

/-- The alignment can depend on the sum of squared defects without changing
the common choice of amplitude derivative for other words. -/
theorem word_price {K D : ℝ}
    (hp : ∀ l : ℝ, 0 < l → l < 1 →
      ∃ y : ℝ, 0 ≤ y ∧ y ≤ loss l * D ∧ priced l y K D) : K ≤ 1.706 := by
  rcases le_total D 0.6 with h₁|h₁
  · obtain ⟨y,hy,hy',h⟩ := hp (45/53) (by norm_num) (by norm_num)
    rw [loss_of_square (v:=28/53) (by norm_num) (by norm_num)] at hy'
    rcases le_total y 0.12 with hy₁|hy₁
    · exact (spend h rowLow (by norm_num) (by norm_num) (by norm_num) hy hy₁).trans (by linarith)
    · exact (spend h rowMid (by norm_num) (by norm_num) (by norm_num) hy₁
        (by linarith)).trans (by linarith)
  rcases le_total D 1.2 with h₂|h₂
  · obtain ⟨y,hy,hy',h⟩ := hp (4/5) (by norm_num) (by norm_num)
    rw [loss_of_square (v:=3/5) (by norm_num) (by norm_num)] at hy'
    rcases le_total y 0.25 with hy₁|hy₁
    · exact (spend h rowNext (by norm_num) (by norm_num) (by norm_num) hy hy₁).trans (by linarith)
    · exact (spend h rowTurn (by norm_num) (by norm_num) (by norm_num) hy₁
        (by linarith)).trans (by linarith)
  rcases le_total D 2 with h₃|h₃
  · obtain ⟨y,hy,hy',h⟩ := hp (48/73) (by norm_num) (by norm_num)
    rw [loss_of_square (v:=55/73) (by norm_num) (by norm_num)] at hy'
    exact (spend h rowFar (by norm_num) (by norm_num) (by norm_num) hy
        (by linarith)).trans (by linarith)
  obtain ⟨y,hy,_,h⟩ := hp (8/17) (by norm_num) (by norm_num)
  rcases le_total y (1/2) with hy₁|hy₁
  · exact (spend h rowEnd (by norm_num) (by norm_num) (by norm_num) hy
      (by linarith)).trans (by linarith)
  · linarith only [h _ _ _ (by norm_num) (by norm_num) (by norm_num) rowTail,tail y hy₁]

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
