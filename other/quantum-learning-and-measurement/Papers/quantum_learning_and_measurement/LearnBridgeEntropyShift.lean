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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorNoise

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centered entropy and changes of a positive outcome probability
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open ProductTest

variable {α β δ ρ κ p q b c u v a h e : ℝ} {X : Type} [Fintype X]

namespace Info

open Real

/-- `shift` is given by `q * log (q/p) - (q-p)`. -/
def shift (q p : ℝ) := q * log (q/p) - (q-p)

theorem shift_nonneg (hq : 0 < q) (hp : 0 < p) : 0 ≤ shift q p := by
  rw [shift,sub_nonneg]
  refine le_trans (b := q * (1-(q/p)⁻¹)) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by positivity)) hq.le)
  rw [inv_div]
  field_simp

theorem shift_chi (hq : 0 < q) (hp : 0 < p) : shift q p ≤ (q-p)^2/p := by
  unfold shift
  refine (sub_le_sub (mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hq hp)) hq.le) le_rfl).trans_eq ?_
  field_simp

theorem log_lower (hx : 0 ≤ x) : x/(1+x) ≤ log (1+x) := by
  exact le_trans (le_of_eq (by field_simp; ring))
    (one_sub_inv_le_log_of_pos (by positivity : 0 < 1+x))

theorem log_upper (hx : 0 ≤ x) : log (1+x) ≤ x :=
  (log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

theorem log_scale (hc : 0 ≤ c) (hx : 0 ≤ x) :
    log (1+c*x) ≤ (1+c) * log (1+x) := by
  have hh := log_le_sub_one_of_pos (div_pos
    (show 0 < 1+c*x by positivity) (show 0 < 1+x by positivity))
  rw [log_div (by positivity) (by positivity)] at hh
  have h₁ : (1+c*x)/(1+x) - 1 ≤ c * (x/(1+x)) := by
    field_simp
    linarith
  linarith [h₁.trans (mul_le_mul_of_nonneg_left (log_lower hx) hc)]

theorem shift_log (hq : 0 < q) (hp : 0 < p) :
    shift q p ≤ 2*|q-p| * log (1+|q-p|/p) := by
  rcases le_total p q with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),show 1 + (q-p)/p = q/p by field_simp; ring]
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at hh
    have hl := mul_nonneg (sub_nonneg.mpr h) (log_nonneg ((one_le_div hp).mpr h))
    unfold shift
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  have h₀ := sub_nonneg.mpr h
  refine (shift_chi hq hp).trans ?_
  have h₁ : (p-q)/p ≤ 2 * log (1 + (p-q)/p) := by
    have hw : (p-q)/p ≤ 1 := (div_le_one hp).mpr (by linarith)
    have ht := div_nonneg h₀ hp.le
    exact le_trans (b := 2*((p-q)/p / (1+(p-q)/p)))
      (by rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
          nlinarith)
      (mul_le_mul_of_nonneg_left (log_lower ht) zero_le_two)
  exact le_trans (le_of_eq (by ring : (q-p)^2/p = (p-q)*((p-q)/p)))
    ((mul_le_mul_of_nonneg_left h₁ h₀).trans_eq (by ring))

theorem shift_le_log (hq : 0 < q) (hp : 0 < p) (h : |q - p| ≤ u) :
    shift q p ≤ 2*u * log (1+u/p) := by
  have hh := div_nonneg (abs_nonneg (q-p)) hp.le
  refine (shift_log hq hp).trans (mul_le_mul (by linarith) ?_
    (log_nonneg (le_add_of_nonneg_right hh)) (mul_nonneg zero_le_two ((abs_nonneg _).trans h)))
  exact log_le_log (by positivity) (add_le_add le_rfl (div_le_div_of_nonneg_right h hp.le))


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
