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

public import Papers.arxiv_2612_42617.PolynomialCount

/-! # The clean crossover for a polynomial covariance envelope -/

@[expose] public section

namespace Papers.arxiv_2612_42617

private theorem polynomial_budget_iff {R ν σ s z w : ℝ} {n : ℕ}
    (hR : 0 < R) (hσ : 0 < σ) (hn : 0 < n) (hs : 0 < s)
    (hw : 0 ≤ w) (hexp : 0 < ν + z) :
    R^2 * s^ν ≤ σ*(w/s^z)/n ↔ s ≤ (σ*w/(R^2*n))^(ν+z)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hbase : 0 ≤ σ*w/(R^2*n) := by positivity
  rw [← Real.rpow_le_rpow_iff hs.le (Real.rpow_nonneg hbase _) hexp,
    Real.rpow_inv_rpow hbase hexp.ne', Real.rpow_add hs,
    le_div_iff₀ (mul_pos (sq_pos_of_pos hR) hn'),
    ← mul_div_assoc, le_div_iff₀ hn', le_div_iff₀ (Real.rpow_pos_of_pos hs z)]
  ring_nf

/-- Finite-sample bounds on the actual supremum defining the clean crossover.
The lower algebraic scale must be under the spectral head and its corresponding
rank must fit in the ambient dimension. Both conditions eventually hold in the
proportional regime. -/
theorem polynomial_cleanCrossoverScale_bounds {p n : ℕ} {spectra : Set (Fin p → ℝ)}
    {a L U R ν σ : ℝ} (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R)
    (hν : 0 < ν) (hσ : 0 < σ) (hn : 0 < n)
    (hne : spectra.Nonempty) (hd : ∀ d ∈ spectra, HasPolynomialSpectrum d a L U) :
    let x := (σ * L^a⁻¹ / (2*R^2*n))^(ν+a⁻¹)⁻¹
    x ≤ L → (L/x)^a⁻¹ ≤ (p:ℝ) →
      x ≤ cleanCrossoverScale n spectra R ν σ ∧
      cleanCrossoverScale n spectra R ν σ ≤ (σ * U^a⁻¹ / (R^2*n))^(ν+a⁻¹)⁻¹ := by
  intro x hxL hcap
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < x := by dsimp only [x]; positivity
  have he := add_pos hν (inv_pos.mpr ha)
  let S := {s : ℝ | 0 < s ∧ R^2*s^ν ≤ σ*classEigenvalueCount spectra s/n}
  have hmem : x ∈ S := by
    have hcount := polynomial_classCount_lower hne hd ha hx hxL
    rw [min_eq_right hcap, Real.div_rpow hL.le hx.le] at hcount
    have hscale : R^2*x^ν ≤ σ*((L^a⁻¹/2)/x^a⁻¹)/n := by
      apply (polynomial_budget_iff hR hσ hn hx (by positivity) he).2
      dsimp only [x]
      apply le_of_eq
      congr 1
      ring
    refine ⟨hx, hscale.trans ?_⟩
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_mul_of_nonneg_left _ hσ.le
    simpa only [div_right_comm (L^a⁻¹) 2 (x^a⁻¹)] using hcount
  have hub : ∀ s ∈ S, s ≤ (σ*U^a⁻¹/(R^2*n))^(ν+a⁻¹)⁻¹ := by
    rintro s ⟨hs, hb⟩
    apply (polynomial_budget_iff hR hσ hn hs (by positivity) he).1
    apply hb.trans
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_mul_of_nonneg_left _ hσ.le
    have hcount := (polynomial_classCount_upper hne hd ha hU hs).trans (min_le_right _ _)
    rwa [Real.div_rpow hU.le hs.le] at hcount
  exact ⟨le_csSup ⟨_, hub⟩ hmem, csSup_le ⟨x, hmem⟩ hub⟩

end Papers.arxiv_2612_42617
