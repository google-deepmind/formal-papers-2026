/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Noise Window for Polar Filtering (28 December 2026).
https://hexagonmath.org/2612.10473
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean companion at revision
f06f1b53e7cf86419853ef92a98382425479cbe9 in https://github.com/SamPetkov/polar-noise-window.
Changes include module boundaries, imports, namespaces, visibility and documentation.
-/

public import Papers.other_polar_noise_window.Moments

/-!
# Corollary 6.1 for positive probability vectors

Normalizing the geometric mean supplies the weights. The square root of the likelihood
ratio and its reciprocal have equal weighted means, and the two cubic excesses become
the shifted Pearson divergences after a common rescaling.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace Divergence
open SpectralTight
noncomputable section

variable {T : ℕ}

/-- Bhattacharyya coefficient of two finite distributions. -/
def affinity (p q : Fin T → ℝ) : ℝ := ∑ i, Real.sqrt (p i * q i)

/-- Pearson chi-squared divergence of `p` relative to `q`. -/
def chiSq (p q : Fin T → ℝ) : ℝ := ∑ i, (p i - q i) ^ 2 / q i

/-- Common shift in the two directed divergences. -/
def deficit (p q : Fin T → ℝ) : ℝ := (1 / affinity p q) ^ 2 - 1

variable {p q : Fin T → ℝ}

/-- Distinct positive probability vectors have affinity strictly between zero and one. -/
theorem affinity_bounds (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) (hne : p ≠ q) :
    0 < affinity p q ∧ affinity p q < 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  constructor
  · exact Finset.sum_pos (fun i _ => Real.sqrt_pos.mpr (mul_pos (hp i) (hq i)))
      ⟨j, Finset.mem_univ j⟩
  have hr : Real.sqrt (p j) ≠ Real.sqrt (q j) :=
    fun h => hj ((Real.sqrt_inj (hp j).le (hq j).le).mp h)
  have hpos : 0 < ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr hr)⟩
  have hsum : ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 2 * (1 - affinity p q) := by
    calc
      _ = ∑ i, (p i + q i - 2 * Real.sqrt (p i * q i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.sqrt_mul (hp i).le, sub_sq, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hq i).le]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sp, sq', affinity]
        ring
  linarith only [hpos, hsum]

/-- The shift strictly exceeds the squared Euclidean distance of the square roots. -/
theorem deficit_gt_twice_one_sub_affinity (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) (hne : p ≠ q) :
    2 * (1 - affinity p q) < deficit p q := by
  obtain ⟨hb, hb1⟩ := affinity_bounds hp hq sp sq' hne
  rw [deficit, lt_sub_iff_add_lt, div_pow, one_pow, lt_div_iff₀ (pow_pos hb 2)]
  have h : 0 < 1 + 2 * affinity p q := by positivity
  linarith only [mul_pos (pow_pos (sub_pos.mpr hb1) 2) h]

private lemma chiSq_add_one (hq : ∀ i, 0 < q i) (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) :
    chiSq p q + 1 = ∑ i, p i ^ 2 / q i := by
  calc
    _ = (∑ i, (p i ^ 2 / q i - 2 * p i + q i)) + 1 := by
      unfold chiSq
      refine congrArg (· + (1 : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
      field_simp [(hq i).ne']
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sp, sq']
      ring

private def rootRatio (p q : Fin T → ℝ) (i : Fin T) := Real.sqrt (p i / q i)

private def weight (p q : Fin T → ℝ) (b : ℝ) (i : Fin T) := Real.sqrt (p i * q i) / b

private lemma moments (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) (b : ℝ) :
    (∑ i, weight p q b i * rootRatio p q i) = 1 / b ∧
      U (rootRatio p q) (weight p q b) (1 / b) =
        (1 / b) * (chiSq p q - ((1 / b) ^ 2 - 1)) := by
  have hlin (i : Fin T) : weight p q b i * rootRatio p q i = p i / b := by
    unfold weight rootRatio
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (mul_pos (hp i) (hq i)).le,
      ← mul_div_assoc, mul_right_comm (p i) (q i) (p i), mul_div_cancel_right₀ _ (hq i).ne',
      Real.sqrt_mul_self (hp i).le]
  constructor
  · simp_rw [hlin]
    rw [← Finset.sum_div, sp]
  have hcub (i : Fin T) : weight p q b i * rootRatio p q i ^ 3 = (p i ^ 2 / q i) / b := by
    have hr : rootRatio p q i ^ 2 = p i / q i := Real.sq_sqrt (div_pos (hp i) (hq i)).le
    rw [show rootRatio p q i ^ 3 = rootRatio p q i * rootRatio p q i ^ 2 by ring,
      ← mul_assoc, hlin, hr]
    simp only [div_eq_mul_inv]
    ring
  unfold U
  simp_rw [hcub]
  rw [← Finset.sum_div, ← chiSq_add_one hq sp sq']
  simp only [div_eq_mul_inv]
  ring

/-- Both shifted divergences are strictly positive. Their product has a sharp
lower bound with equality characterized on every coordinate. -/
theorem shifted_product (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) (hne : p ≠ q) :
    0 < chiSq p q - deficit p q ∧ 0 < chiSq q p - deficit p q ∧
    9 * deficit p q ^ 2 ≤ (chiSq p q - deficit p q) * (chiSq q p - deficit p q) ∧
    ((chiSq p q - deficit p q) * (chiSq q p - deficit p q) = 9 * deficit p q ^ 2 ↔
      ∀ i, Real.sqrt (p i / q i) + 1 / Real.sqrt (p i / q i) = 2 / affinity p q) := by
  let b := affinity p q
  let c := 1 / b
  let w := weight p q b
  let x := rootRatio p q
  obtain ⟨hb, hb1⟩ := affinity_bounds hp hq sp sq' hne
  have hc : 1 < c := (one_lt_div₀ hb).mpr hb1
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hx (i) : 0 < x i := Real.sqrt_pos.mpr (div_pos (hp i) (hq i))
  have hw (i) : 0 < w i := div_pos (Real.sqrt_pos.mpr (mul_pos (hp i) (hq i))) hb
  have hsum : ∑ i, w i = 1 := by
    change (∑ i, Real.sqrt (p i * q i) / b) = 1
    rw [← Finset.sum_div]
    exact div_self hb.ne'
  obtain ⟨hwx, hU⟩ : (∑ i, w i * x i) = c ∧ U x w c = c * (chiSq p q - deficit p q) :=
    moments hp hq sp sq' b
  have hwrev : weight q p b = w := by
    funext i
    change Real.sqrt (q i * p i) / b = Real.sqrt (p i * q i) / b
    rw [mul_comm (q i)]
  have hxrev : rootRatio q p = fun i => 1 / x i := by
    funext i
    change Real.sqrt (q i / p i) = 1 / Real.sqrt (p i / q i)
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hrev := moments hq hp sq' sp b
  rw [hwrev, hxrev] at hrev
  have hwinv : ∑ i, w i / x i = c := by
    calc
      _ = ∑ i, w i * (1 / x i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_div, div_eq_mul_inv]
      _ = c := hrev.1
  have hV : V x w c = c * (chiSq q p - deficit p q) := hrev.2
  have hu := U_pos T x w c hx hw hsum hwx hwinv hc
  have hv := V_pos T x w c hx hw hsum hwx hwinv hc
  rw [hU] at hu
  rw [hV] at hv
  have huv : U x w c * V x w c =
      c ^ 2 * ((chiSq p q - deficit p q) * (chiSq q p - deficit p q)) := by
    rw [hU, hV]
    ring
  have hscale : (3 * c * (c ^ 2 - 1)) ^ 2 = c ^ 2 * (9 * deficit p q ^ 2) := by
    change (3 * c * (c ^ 2 - 1)) ^ 2 = c ^ 2 * (9 * (c ^ 2 - 1) ^ 2)
    ring
  have hprod := uv_lower_bound T x w c hx hw hsum hwx hwinv hc
  have heq := uv_eq_iff T x w c hx hw hsum hwx hwinv hc
  rw [huv, hscale] at hprod heq
  have htwo : 2 * c = 2 / affinity p q := by
    change 2 * (1 / affinity p q) = 2 / affinity p q
    rw [← mul_div_assoc, mul_one]
  rw [htwo] at heq
  refine ⟨pos_of_mul_pos_right hu hc0.le, pos_of_mul_pos_right hv hc0.le,
    (mul_le_mul_iff_right₀ (pow_pos hc0 2)).mp hprod, ?_⟩
  exact Iff.trans ⟨congrArg (fun z : ℝ => c ^ 2 * z), mul_left_cancel₀ (pow_pos hc0 2).ne'⟩ heq

/-- Simultaneous sum and product bounds for the original Pearson divergences. -/
theorem sum_product_bounds (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq' : ∑ i, q i = 1) (hne : p ≠ q) :
    8 * deficit p q ≤ chiSq p q + chiSq q p ∧
    16 * deficit p q ^ 2 ≤ chiSq p q * chiSq q p := by
  obtain ⟨hx, hy, hxy, _⟩ := shifted_product hp hq sp sq' hne
  have hd : 0 < deficit p q :=
    lt_trans (mul_pos zero_lt_two (sub_pos.mpr (affinity_bounds hp hq sp sq' hne).2))
      (deficit_gt_twice_one_sub_affinity hp hq sp sq' hne)
  have hs : 8 * deficit p q ≤ chiSq p q + chiSq q p := by
    have hsq : (6 * deficit p q) ^ 2 ≤ (chiSq p q + chiSq q p - 2 * deficit p q) ^ 2 := by
      linarith only [hxy, sq_nonneg (chiSq p q - chiSq q p)]
    have h₁ : 0 ≤ 6 * deficit p q := by positivity
    have h₂ : 0 ≤ chiSq p q + chiSq q p - 2 * deficit p q := by linarith only [hx, hy]
    linarith only [(sq_le_sq₀ h₁ h₂).mp hsq]
  refine ⟨hs, ?_⟩
  linarith only [hxy, mul_le_mul_of_nonneg_left hs hd.le]

end
end Divergence

end

end Papers.other_polar_noise_window
