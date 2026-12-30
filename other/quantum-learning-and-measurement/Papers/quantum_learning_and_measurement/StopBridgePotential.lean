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

public import Papers.quantum_learning_and_measurement.StopBridgeChargeMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


/-- `phi` is given by `(b:ℝ) * Real.log b / 4`. -/
def phi (b : ℕ) := (b:ℝ) * Real.log b / 4

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases h : n = 0
  · simp [h]
  exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h))

lemma phi_nonneg (b : ℕ) : 0 ≤ phi b :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg b)) (by norm_num)

lemma phi_mono : Monotone phi := by
  intro i j hij
  by_cases hi : i = 0
  · rw [hi,show phi 0 = 0 by simp [phi]]
    exact phi_nonneg j
  have hh := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (Nat.cast_le.mpr hij)
  exact div_le_div_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hij) hh (log_nat_nonneg _) (Nat.cast_nonneg _)) (by norm_num)

lemma phi_tangent (hc : a ≤ b) :
    phi b - phi (b-a) ≤ (1 + Real.log b) / 4 * a := by
  by_cases he : a = b
  · subst a
    simp only [phi,Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    linarith [Nat.cast_nonneg (α:=ℝ) b]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.sub_pos_of_lt (hc.lt_of_ne he))
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hh := Real.log_le_sub_one_of_pos (div_pos hb hp)
  rw [Real.log_div hb.ne' hp.ne'] at hh
  have ht := mul_le_mul_of_nonneg_right hh hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at ht
  unfold phi
  rw [Nat.cast_sub hc] at ht ⊢
  linarith

lemma phi_decrease (hb : 0 < b) :
    phi b - E b.sqrt (fun i => phi (b - charge i)) ≤ shifted b.sqrt 0 ^ 2 := by
  have hp := Nat.sqrt_pos.mpr hb
  have hn : 0 ≤ (1 + Real.log b) / 4 := by have := log_nat_nonneg b; positivity
  have hh := E_mono (L:=b.sqrt) (fun _ hi => phi_tangent (charge_allowed hi))
  rw [E_sub,E_const hp,E_mul] at hh
  refine hh.trans ?_
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (charge_upper b.sqrt) hn).trans
    (mul_le_mul_of_nonneg_right (shifted_floor_lower hb) (shifted_nonneg _ le_rfl))

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
