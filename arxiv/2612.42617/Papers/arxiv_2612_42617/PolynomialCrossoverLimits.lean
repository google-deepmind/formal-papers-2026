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

public import Papers.arxiv_2612_42617.PolynomialCrossover
public import Papers.arxiv_2612_42617.PolynomialScale

/-! # Uniform polynomial crossovers in proportional dimension -/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

/-- All nonempty subfamilies of the same polynomial envelope have the same
crossover order. Below, the constants are the finite-sample constants from the
count bounds. Only a positive lower aspect ratio is needed. -/
theorem polynomial_crossover_eventually {p : ℕ → ℕ} {a L U R ν σ φlo : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hν : 0 < ν)
    (hσ : 0 < σ) (hφ : 0 < φlo) (hdim : ∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ) / n) :
    let e := a/(a*ν+1)
    let l := (σ * L^a⁻¹ / (2*R^2))^e
    let u := (σ * U^a⁻¹ / R^2)^e
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Fin (p n) → ℝ), S.Nonempty →
      (∀ d ∈ S, HasPolynomialSpectrum d a L U) →
      l*(n:ℝ)^(-e) ≤ cleanCrossoverScale n S R ν σ ∧
        cleanCrossoverScale n S R ν σ ≤ u*(n:ℝ)^(-e) ∧
        (L/(l*(n:ℝ)^(-e)))^a⁻¹ ≤ (p n : ℝ) := by
  intro e l u
  have he : 0 < e := by dsimp [e]; positivity
  have heq : (ν+a⁻¹)⁻¹ = e := by dsimp [e]; field_simp
  have hsub : e*a⁻¹ < 1 := by
    dsimp only [e]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ ha.ne']
    exact (div_lt_one (by positivity)).mpr (by linarith [mul_pos ha hν])
  let B := σ*L^a⁻¹/(2*R^2)
  let C := σ*U^a⁻¹/R^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hx : Tendsto (fun n : ℕ => (B/n)^e) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat B).rpow_const_nhds_zero he
  have hcap := (polynomial_countScale_div_tendsto_zero hB hL hsub).eventually_le_const hφ
  filter_upwards [hdim, hx.eventually_le_const hL, hcap, eventually_gt_atTop (0 : ℕ)]
    with n hpn hxn hcapn hn
  intro S hne hs
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hfits : (L/(B/n)^e)^a⁻¹ ≤ (p n : ℝ) :=
    (div_le_div_iff_of_pos_right hn').mp (hcapn.trans hpn)
  have h := polynomial_cleanCrossoverScale_bounds ha hL hU hR hν hσ hn hne hs
  dsimp only at h
  rw [heq, ← div_div, ← div_div (σ*U^a⁻¹)] at h
  obtain ⟨hl,hu⟩ := h hxn hfits
  have expand (z : ℝ) (hz : 0 < z) : (z/(n:ℝ))^e = z^e*(n:ℝ)^(-e) := by
    rw [Real.div_rpow hz.le hn'.le, Real.rpow_neg hn'.le, div_eq_mul_inv]
  rw [expand B hB] at hfits
  exact ⟨(expand B hB).symm.trans_le hl, hu.trans_eq (expand C hC), hfits⟩

end Papers.arxiv_2612_42617
