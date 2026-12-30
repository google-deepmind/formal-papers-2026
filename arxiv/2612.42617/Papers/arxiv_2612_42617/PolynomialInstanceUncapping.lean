/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.PolynomialInstanceProfile
public import Papers.arxiv_2612_42617.PolynomialStructured

/-! # Recovering the full fixed-instance rate below the last eigenvalue -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The structured term covers the missing part of the analytic noise
profile when the finite dimension truncates the head. The two constants
are independent of the sample size and the measurement sequence. -/
theorem polynomialInstance_uncap_total {a ν J m M : ℝ} (σsq : ℝ≥0)
    (ha : 1 < a) (hν : 1 < ν) (hJ : 0 < J) (hm : 0 < m) (hσ : 0 < σsq) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (c : ℝ≥0) {x N : ℝ},
      0 < p → 0 < x → x ≤ 1 → (c:ℝ) ≤ 1 → (p:ℝ)^(-a) ≤ x^ν →
      x ≤ cleanCrossoverScale n {d} 1 ν σsq → cleanCrossoverScale n {d} 1 ν σsq ≤ J*x →
      0 ≤ N → N ≤ M * polynomialInstanceNoiseProfile ν c →
      ((1/(c:ℝ))^a⁻¹ ≤ (p:ℝ) → m * polynomialInstanceNoiseProfile ν c ≤ N) →
      let V := x^ν + polynomialInstanceNoiseProfile ν c
      let W := classStructuredRate n {d} c σsq ν 1 + N
      l*V ≤ W ∧ W ≤ u*V := by
  let C := 2*(2:ℝ)^(ν+1)
  let l := min C⁻¹ m
  let A := (2*J)^ν
  have hC : 0 < C := by dsimp [C]; positivity
  have hl : 0 < l := lt_min (inv_pos.mpr hC) hm
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨l/2, max A M, half_pos hl, lt_max_of_lt_left hA, ?_⟩
  intro p n d c x N hp hx hx₁ hc₁ hcap hxt htx hN hupper hlower V W
  let t := cleanCrossoverScale n {d} 1 ν σsq
  let S := classStructuredRate n {d} c σsq ν 1
  let P := polynomialInstanceNoiseProfile ν c
  have hν₀ := zero_lt_one.trans hν
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty d) _ _ _ _
  have hxν := Real.rpow_nonneg hx.le ν
  have hxν₁ := Real.rpow_le_self_of_le_one hx.le hx₁ hν.le
  have hprofile := polynomialInstanceNoiseProfile_bounds hν (c:ℝ≥0).val_nonneg hc₁
  have hP : 0 ≤ P := (Real.rpow_nonneg c.val_nonneg _).trans hprofile.1
  have hs := structuredRate_crossover_bounds c σsq (Set.singleton_nonempty d) hν₀.le hσ
    (hx.trans_le hxt) rfl
  simp only [one_pow, one_mul] at hs
  have hclean (hc : (c:ℝ) ≤ x) : l*x^ν ≤ W := by
    have h := hs.2 (hc.trans hxt)
    change t^ν ≤ C*S at h
    apply le_trans _ (le_add_of_nonneg_right hN : S ≤ W)
    calc l*x^ν ≤ C⁻¹*x^ν := mul_le_mul_of_nonneg_right (min_le_left ..) hxν
         _ ≤ S := by
           rw [inv_mul_eq_div, div_le_iff₀ hC, mul_comm S];
             exact (Real.rpow_le_rpow hx.le hxt hν₀.le).trans h
  have hnoise (hfits : (1/(c:ℝ))^a⁻¹ ≤ (p:ℝ)) : l*P ≤ W :=
    ((mul_le_mul_of_nonneg_right (min_le_right ..) hP).trans (hlower hfits)).trans
      (le_add_of_nonneg_left hS)
  have hboth : l*x^ν ≤ W ∧ l*P ≤ W := by
    by_cases hfits : (1/(c:ℝ))^a⁻¹ ≤ (p:ℝ)
    · refine ⟨?_, hnoise hfits⟩
      rcases le_or_gt (c:ℝ) x with hcx | hxc
      · exact hclean hcx
      · exact (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hx.le hxc.le hν₀.le).trans hprofile.1) hl.le).trans (hnoise hfits)
    · have hcsmall : (c:ℝ) ≤ x^ν := by
        rcases eq_zero_or_pos c with rfl | hc
        · exact hxν
        · exact (polynomialInstance_noise_below_cap hc (zero_lt_one.trans ha) (Nat.cast_pos.mpr hp)
            (le_of_not_ge hfits)).trans hcap
      have hpay := hclean (hcsmall.trans hxν₁)
      exact ⟨hpay, (mul_le_mul_of_nonneg_left (hprofile.2.trans hcsmall) hl.le).trans hpay⟩
  have hSU : S ≤ A*x^ν := calc
    S ≤ (2*t)^ν := hs.1
    _ ≤ ((2*J)*x)^ν := Real.rpow_le_rpow (by positivity [hx.trans_le hxt])
      (by dsimp [t]; linarith) hν₀.le
    _ = A*x^ν := Real.mul_rpow (by positivity) hx.le
  constructor
  · change l/2*(x^ν+P) ≤ W
    linarith only [hboth.1,hboth.2]
  · change S+N ≤ max A M*(x^ν+P)
    rw [mul_add]
    exact add_le_add (hSU.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hxν))
      (hupper.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hP))

end Papers.arxiv_2612_42617
