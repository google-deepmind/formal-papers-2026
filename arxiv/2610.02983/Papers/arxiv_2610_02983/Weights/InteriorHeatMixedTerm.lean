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

public import Papers.arxiv_2610_02983.Spatial.DirectionalYoung
public import Papers.arxiv_2610_02983.Weights.InteriorHeatCoefficients

/-! Uniform mixed-term control for the actual Gaussian auxiliary coefficient. -/
public noncomputable section

open Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem interiorGaussianHeatPsi_uniform_energy_bound {S : Set (SpatialCoordinates d)}
    (hS : Bornology.IsBounded S) (c : SpatialCoordinates d) {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q →
      ∀ t : ℝ, 1 ≤ q t → ∀ x ∈ S,
      directionalEnergy spaceTimeSpatialDirection (interiorGaussianHeatPsi c l q) (t,x) ≤
        (C*(q t)^2)*(q t*l*interiorGaussian c l x) := by
  let P : SpatialCoordinates d → ℝ := fun x => 8*l^3*‖x-c‖^2+(8-4*(d:ℝ))*l^2
  let H : SpatialCoordinates d → ℝ := fun x => interiorGaussian c l x*(P x)^2*‖x-c‖^2/l
  have hφ := (interiorGaussian_contDiff c l).continuous
  have hP : Continuous P := by fun_prop
  have hH : Continuous H := by fun_prop
  obtain ⟨K,hK⟩ := hS.isCompact_closure.exists_bound_of_continuousOn hH.continuousOn
  let C := |K|+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro q hq t ht x hx
  have hb : H x ≤ C := by
    have hh := hK x (subset_closure hx)
    rw [Real.norm_eq_abs] at hh
    dsimp only [C]
    linarith [le_abs_self (H x),le_abs_self K]
  have he : directionalEnergy spaceTimeSpatialDirection (interiorGaussianHeatPsi c l q) (t,x)=
      (q t)^2*l*interiorGaussian c l x*H x := by
    rw [interiorGaussianHeatPsi_energy c l hq]
    dsimp only [H,P]
    field_simp
  rw [he]
  have hq0 : 0 ≤ q t := by linarith
  have hφ0 := (interiorGaussian_pos c l x).le
  have h1 := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (q t)^2*l*interiorGaussian c l x by positivity)
  have h2 := mul_nonneg (show 0 ≤ C*(q t)^2*l*interiorGaussian c l x by positivity)
    (sub_nonneg.mpr ht)
  nlinarith

theorem interiorGaussianHeat_mixed_term_bound {S : Set (SpatialCoordinates d)}
    (hS : Bornology.IsBounded S) (c : SpatialCoordinates d) {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q →
      ∀ z : (ℝ × SpatialCoordinates d) → ℝ, ∀ t : ℝ, 1 ≤ q t → ∀ x ∈ S,
      2*directionalPair spaceTimeSpatialDirection (interiorGaussianHeatPsi c l q) z (t,x)*z (t,x) ≤
        q t*l*interiorGaussian c l x*directionalEnergy spaceTimeSpatialDirection z (t,x)+
          C*(q t)^2*(z (t,x))^2 := by
  obtain ⟨C,hC,hbound⟩ := interiorGaussianHeatPsi_uniform_energy_bound hS c hl
  refine ⟨C,hC,?_⟩
  intro q hq z t ht x hx
  have hq0 : 0 < q t := by linarith
  exact directionalPair_young _ _ _ _ (by positivity [interiorGaussian_pos c l x])
    (hbound q hq t ht x hx)

end Papers.arxiv_2610_02983
