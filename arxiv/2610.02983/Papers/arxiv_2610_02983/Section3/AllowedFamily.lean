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

public import Papers.arxiv_2610_02983.Section3.SignedUniform

/-! Exactly A2 and both A3 bounds for the allowed positive/inverse profile
family. No conclusion, interpolation inequality or error bound is a field. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Section3
variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
  {V D : Submodule ℝ (Lp ℝ 2 ν)} (hV : V ≤ sobolevSubspace d m ν S)
  (hD : D ≤ sobolevSubspace d (2 * m) ν S) (a : V → V → ℝ) (A : D →ₗ[ℝ] Lp ℝ 2 ν)
  (ρ : SpatialProfile ν) (w : TimeWeight) (c C Ccomm τStar : ℝ)

/-- The family of signed weight estimates and conjugated-form bounds for all allowed parameters. -/
structure AllowedFamily : Prop where
  data : ∀ (e : Bool) (τ : ℝ), |τ| ≤ τStar →
    AllowedWeightData hS hν hV hD a A (ρ.signed e) w τ c C Ccomm
  upper : ∀ (e : Bool) (τ : ℝ), |τ| ≤ τStar → ∀ (t : ℝ) (v z : V),
    |a v z| ≤ C*conformingWeightedNorm hS hν hV (w.q t) ((ρ.signed e).multiplier w τ t) v *
      conformingWeightedNorm hS hν hV (w.q t) ((ρ.signed e).neg.multiplier w (-τ) t) z

theorem AllowedFamily.inverse (h : AllowedFamily hS hν hV hD a A ρ w c C Ccomm τStar)
    (e : Bool) (τ : ℝ) (hτ : |τ| ≤ τStar) :
    AllowedWeightData hS hν hV hD a A (ρ.signed e).neg w (-τ) c C Ccomm := by
  rw [ρ.signed_neg]
  exact h.data (!e) (-τ) (by simpa only [abs_neg] using hτ)
end Papers.arxiv_2610_02983.Section3
