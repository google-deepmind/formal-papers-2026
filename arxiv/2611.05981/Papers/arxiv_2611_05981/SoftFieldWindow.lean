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

public import Papers.arxiv_2611_05981.SoftFieldScale
import Mathlib.Tactic.Linarith

/-!
# Cost of the window and moment bounds for a truncated field
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law} {T : ℝ}

theorem Regular.total_nonneg (h : Regular L) : 0 ≤ L.total := tsum_nonneg h.nonneg

theorem Regular.h_nonneg (h : Regular L) : 0 ≤ L.h := h.pair_nonneg ratio_test

theorem Regular.total_le (h : Regular L) : L.total ≤ 2 * L.h := by
  have hh := mul_le_mul_of_nonneg_right half_le h.total_nonneg
  linarith only [hh, h.h_bounds.1]

theorem Regular.u_nonneg (h : Regular L) : 0 ≤ L.u :=
  tsum_nonneg fun i ↦ mul_nonneg (h.nonneg i) (cosh_pos _).le

theorem Window.bound {f : ℝ → ℝ} {b : ℝ} (h : Window L T) (hr : Regular L)
    (hs : Summable (fun i ↦ L.mass i * f (L.value i)))
    (hf : ∀ z, |z| ≤ T → f z ≤ b) : L.pair f ≤ b * L.total := by
  rw [Law.total, ← tsum_mul_left]
  refine hs.tsum_le_tsum ?_ (hr.finite.mul_left _)
  intro i
  by_cases hi : L.mass i = 0
  · rw [hi, zero_mul, mul_zero]
  exact (mul_le_mul_of_nonneg_left (hf _ (h i hi)) (hr.nonneg i)).trans_eq (mul_comm _ _)

theorem Window.first_le (h : Window L T) (hr : Regular L) : L.first ≤ T * L.total :=
  h.bound (f := abs) hr hr.first_finite (fun _ he ↦ he)

theorem Window.u_le (h : Window L T) (hr : Regular L) : L.u ≤ exp T * L.total := by
  refine h.bound (f := cosh) hr hr.cosh ?_
  intro z hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  rw [cosh_eq]
  linarith only [exp_monotone h₂, exp_monotone (neg_le.mp h₁)]

theorem Regular.clip_first (h : Regular L) (T : ℝ) : (L.clip T).first ≤ L.first :=
  (h.clip T).first_finite.tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_right (h.clip_le T i).2 (abs_nonneg _)) h.first_finite

/-- Each unit of potential lost in the tails consumes at least T units
of the first moment. The moment remaining in the center is retained. -/
theorem Regular.clip_loss (h : Regular L) (ht : 0 ≤ T) :
    T * (L.h - (L.clip T).h) ≤ L.first - (L.clip T).first := by
  have hc := h.clip T
  let U (i : L.Sample) := (L.clip T).mass i
  have h₁ : Summable (fun i ↦ U i * ratio (L.value i)) := hc.h_finite
  have h₂ : Summable (fun i ↦ U i * |L.value i|) := hc.first_finite
  change T * (L.h - ∑' i, U i * ratio (L.value i)) ≤ L.first - ∑' i, U i * |L.value i|
  rw [Law.h, Law.first, ← h.h_finite.tsum_sub h₁, ← h.first_finite.tsum_sub h₂,
    ← tsum_mul_left]
  refine ((h.h_finite.sub h₁).mul_left _).tsum_le_tsum ?_ (h.first_finite.sub h₂)
  intro i
  by_cases hi : |L.value i| ≤ T
  · simp [U, Law.clip, hi]
  · simp only [U, Law.clip, ite_eq_right hi, zero_mul, sub_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right ht
      (ratio_bounds _).2).trans (le_of_not_ge hi)) (h.nonneg _)

end

end

end Papers.arxiv_2611_05981.SoftField
