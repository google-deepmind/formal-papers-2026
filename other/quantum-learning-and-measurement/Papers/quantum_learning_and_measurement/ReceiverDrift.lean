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

public import Papers.quantum_learning_and_measurement.ReceiverWindow
public import Papers.quantum_learning_and_measurement.ReceiverUnits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform change of the squared directional support
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `inflate` is given by `(1+1/k)*q + (1+k)*t^2`. -/
def inflate (k q t : ℝ) := (1+1/k)*q + (1+k)*t^2

theorem square_shift {x y t k : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (h : x ≤ y + t) :
    x^2 ≤ inflate k (y^2) t := by
  apply le_trans (pow_le_pow_left₀ hx h 2)
  rw [inflate]
  field_simp
  nlinarith only [sq_nonneg (y-k*t)]

theorem visibility_bounds (n : ℕ) : 0 ≤ visibility n ∧ visibility n ≤ 1 := by
  unfold visibility
  exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem block_drift {c w : Fit} {r k : ℝ} (h : Window c r w) (hk : 0 < k) (p : List Panel) :
    (visibility p.length * blockSpeed w p)^2 ≤
    inflate k ((visibility p.length * blockSpeed c p)^2) (p.length*(12*r)) := by
  obtain ⟨hv,hu⟩ := visibility_bounds p.length
  have hr := h.nonneg
  refine square_shift hk (mul_nonneg hv (speed_nonneg _ _)) ?_
  apply le_trans (mul_le_mul_of_nonneg_left (speed_change p h) hv)
  rw [mul_add]
  exact add_le_add_right (mul_le_of_le_one_left (by positivity) hu) _

theorem plan_drift {c w : Fit} {r k : ℝ} (h : Window c r w) (hk : 0 < k)
    (g : List (List Panel)) :
    planValue w g ≤ inflate k (planValue c g) (g.flatten.length*(12*r)) := by
  have hr := h.nonneg
  induction g with
  | nil => simp [planValue,inflate]
  | cons p g ih =>
    have hp := block_drift h hk p
    have hv := add_le_add hp ih
    have hn : 0 ≤ 2*(1+k)*(p.length:ℝ)*g.flatten.length*(12*r)^2 := by positivity
    simp only [planValue,List.map_cons,List.sum_cons,inflate,List.flatten_cons,List.length_append,
      Nat.cast_add] at hv ⊢
    linarith only [hv,hn]


theorem envelope_lt {k r U D L : ℕ} (hk : 0 < k) (hd : 0 < D)
    (h : (k + 1) * (U + k * (200 * (12 * r)) ^ 2) * D ^ 2 < k * (L * lowScale) ^ 2) :
    inflate k U (200*(12*(r:ℝ))) < precisionAt L D := by
  have he : ((k:ℝ)+1)*(U+k*(200*(12*(r:ℝ)))^2)*D^2 < (k:ℝ)*(L*(lowScale:ℝ))^2 := by
    exact_mod_cast h
  apply lt_of_lt_of_le (b := ((L:ℝ)*lowScale / D)^2)
  · rw [inflate]
    field_simp
    linarith only [he]
  · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left scale_bounds.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) 2

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
