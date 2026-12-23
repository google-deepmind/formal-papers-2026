module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WeakEnvelope

/-!
# Regularizing the conditional density by a continuous multiplier
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

variable {X : Type} {a b : X → ℝ}

/-- Continuous approximation to the reciprocal, set to zero at zero. -/
@[expose] def inverse (n : ℕ) (x : ℝ) := x / (1 / ((n : ℝ) + 1) + x ^ 2)

theorem continuous_inverse (n : ℕ) : Continuous (inverse n) :=
  continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x ↦ by
    change 1 / ((n : ℝ) + 1) + x ^ 2 ≠ 0
    positivity)

theorem inverse_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ inverse n x := by
  unfold inverse
  positivity

theorem inverse_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : inverse n x ≤ x⁻¹ := by
  obtain he|hp := hx.eq_or_lt
  · simp [← he, inverse]
  rw [inverse, ← one_div x]
  exact (div_le_div_iff₀ (by positivity) hp).mpr (by
    rw [one_mul, ← sq]
    exact le_add_of_nonneg_left (by positivity))

theorem inverse_limit (x : ℝ) : Tendsto (fun n ↦ inverse n x) atTop (𝓝 x⁻¹) := by
  by_cases he : x = 0
  · simp [he, inverse]
  have ht := (tendsto_const_nhds (x := x)).div
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const (x ^ 2))
    (by rw [zero_add]; exact pow_ne_zero _ he)
  rw [zero_add, show x / x ^ 2 = x⁻¹ by field_simp] at ht
  exact ht

/-- Approximation to the Radon-Nikodym density `b/a`. -/
@[expose] def smooth (a b : X → ℝ) (n : ℕ) (x : X) := inverse n (a x) * b x

theorem smooth_continuous [TopologicalSpace X] (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous (smooth a b n) := ((continuous_inverse n).comp ha).mul hb

theorem smooth_pos (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (n : ℕ) (x : X) :
    0 ≤ smooth a b n x := mul_nonneg (inverse_nonneg _ (ha _)) (hb _)

theorem smooth_le (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (n : ℕ) (x : X) :
    smooth a b n x ≤ b x / a x := by
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inverse_le _ (ha x)) (hb x)

theorem smooth_self (ha : ∀ x, 0 ≤ a x) (n : ℕ) (x : X) : smooth a a n x ≤ 1 := by
  by_cases he : a x = 0
  · simp [smooth, he]
  exact (smooth_le ha ha n x).trans_eq (div_self he)

theorem smooth_limit (a b : X → ℝ) (x : X) :
    Tendsto (fun n ↦ smooth a b n x) atTop (𝓝 (b x / a x)) := by
  rw [div_eq_inv_mul]
  exact (inverse_limit (a x)).mul_const _

theorem continuous_vanishing [TopologicalSpace X] {u f : X → ℝ} (hu : Continuous u) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (hf : ∀ x, u x ≠ 0 → ContinuousAt f x) :
    Continuous (fun x ↦ u x * f x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : u x = 0
  · change Tendsto _ _ (𝓝 (u x * f x))
    rw [hx, zero_mul, tendsto_zero_iff_abs_tendsto_zero]
    have ht := (hu.continuousAt (x := x)).tendsto.abs.mul_const C
    rw [hx, abs_zero, zero_mul] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ abs_nonneg _) fun y ↦ ?_
    rw [Function.comp_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  exact hu.continuousAt.mul (hf x hx)

end

end

end Papers.arxiv_2611_05981.Weak
