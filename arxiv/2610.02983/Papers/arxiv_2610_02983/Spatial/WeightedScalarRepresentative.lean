module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.WeightedL2

/-! Scalar weighted norm formulas for actual almost-everywhere representatives. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.BoundedMultiplier
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (w : BoundedMultiplier μ)

theorem integrable_scalar_density_ae (u : Lp ℝ 2 μ) (f : X → ℝ) (hf : u =ᵐ[μ] f) :
    Integrable (fun x => |w.value x|^2*(f x)^2) μ := by
  apply (w.integrable_density u).congr
  filter_upwards [hf] with x hx
  simp only [hx,Real.norm_eq_abs,sq_abs]

theorem seminorm_sq_scalar_ae (u : Lp ℝ 2 μ) (f : X → ℝ) (hf : u =ᵐ[μ] f) :
    (w.seminorm u)^2=∫ x, |w.value x|^2*(f x)^2 ∂μ := by
  rw [w.seminorm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp only [hx,Real.norm_eq_abs,sq_abs]

end Papers.arxiv_2610_02983.BoundedMultiplier
