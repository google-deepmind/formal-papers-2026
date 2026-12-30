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

public import Papers.arxiv_2612_42617.PolynomialStructured
public import Papers.arxiv_2612_42617.PolynomialPerturbation

/-! # The two minimax rate functionals on one polynomial spectrum -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The sum of structured and perturbation costs on each admissible spectrum.
The clean lower crossover candidate x has its counting scale inside the ambient
dimension. Measurement noise itself may be arbitrarily far below the last
eigenvalue, including zero. -/
theorem polynomial_instanceMatchingFunctional {a L U R ν J : ℝ} (σsq : ℝ≥0)
    (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hJ : 0 < J) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (c : ℝ≥0) {x : ℝ},
      HasPolynomialSpectrum d a L U → 0 < p → 0 < x →
      x ≤ cleanCrossoverScale n {d} R ν σsq → cleanCrossoverScale n {d} R ν σsq ≤ J*x →
      (L/x)^a⁻¹ ≤ (p:ℝ) → (c:ℝ) ≤ 1 → (c:ℝ) ≤ L →
      let V := x^ν + (c:ℝ)^(min ν 2)
      let S := classStructuredRate n {d} c σsq ν R + sourcePerturbationRate d c ν R
      m*V ≤ S ∧ S ≤ M*V := by
  let H := R^2*L^(ν+1)/(U+1)^3
  let G := R^2/(1+U*(2:ℝ)^a/L)^3
  let B := R^2*(max 1 U)^(ν-min ν 2)
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨l,u,hl,hu,h⟩ := crossover_measurement_sum_bounds (B:=B) σsq hR hν hJ hσ hH hG
  refine ⟨l,u,hl,hu,?_⟩
  intro p n d c x hs hp hx hxt htx hcap hc₁ hcL
  apply h d c hx hxt htx hc₁ (polynomial_perturbation_lower_head c hs ha hL hU hν hp hc₁) _
    (polynomial_perturbation_upper c hs ha hL hU hν)
  intro hxc
  have hcapc := (Real.rpow_le_rpow (div_nonneg hL.le c.val_nonneg)
    (div_le_div_of_nonneg_left hL.le hx hxc.le) (inv_nonneg.mpr ha.le)).trans hcap
  exact polynomial_perturbation_lower_crossing c hs ha hL hU hν (hx.trans hxc) hcL hcapc

end Papers.arxiv_2612_42617
