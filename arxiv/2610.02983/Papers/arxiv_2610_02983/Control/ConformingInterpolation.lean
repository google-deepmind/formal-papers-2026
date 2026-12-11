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

public import Papers.arxiv_2610_02983.Control.ConformingProjectionError
public import Papers.arxiv_2610_02983.Section4.ApproximationData

/-! The original N3 bounds follow from actual interpolation errors, weighted
L² projection stability, and a weighted inverse estimate. The local estimates
are explicit inputs; no concrete mesh is asserted here. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
  {V D : Submodule ℝ (Lp ℝ 2 ν)} (hV : V ≤ sobolevSubspace d m ν S)
  (hD : D ≤ sobolevSubspace d (2 * m) ν S) (hDV : D ≤ V)
  (X : Submodule ℝ (Lp ℝ 2 ν)) [CompleteSpace X] (hX : X ≤ V)
  (g : TimeGrid) (ρ : SpatialProfile ν) (w : TimeWeight) (τ : ℝ)

/-- The interpolant can be the actual nodal interpolant; linearity is not
needed for this projection-error step. ζ is the auxiliary mesh-weight. -/
structure ConformingInterpolationBounds (I : D → X) (ζ : ℝ → BoundedMultiplier ν)
    (CI Cp CE C0 Cζ mesh : ℝ) : Prop where
  projection : ∀ t ∈ Icc 0 g.period, ∀ u : Lp ℝ 2 ν,
    (ρ.multiplier w τ t).seminorm (X.orthogonalProjectionOnto u : Lp ℝ 2 ν) ≤
      Cp*(ρ.multiplier w τ t).seminorm u
  auxiliary_projection : ∀ t ∈ Icc 0 g.period, ∀ u : Lp ℝ 2 ν,
    (ζ t).seminorm (X.orthogonalProjectionOnto u : Lp ℝ 2 ν) ≤ Cp*(ζ t).seminorm u
  inverse : ∀ t ∈ Icc 0 g.period, ∀ x : X,
    conformingWeightedNorm hS hν hV (w.q t) (ρ.multiplier w τ t) (X.inclusion hX x) ≤
      CI*(ζ t).seminorm (x : Lp ℝ 2 ν)
  energy : ∀ t ∈ Icc 0 g.period, ∀ v : D,
    conformingWeightedNorm hS hν hV (w.q t) (ρ.multiplier w τ t)
      (Submodule.inclusion hDV v-X.inclusion hX (I v)) ≤
      CE*mesh*conformingParameterNorm hS hν hD (w.q t) (ρ.multiplier w τ t) v
  l2 : ∀ t ∈ Icc 0 g.period, ∀ v : D,
    (ρ.multiplier w τ t).seminorm ((v : Lp ℝ 2 ν)-(I v : Lp ℝ 2 ν)) ≤
      C0*mesh^2*conformingParameterNorm hS hν hD (w.q t) (ρ.multiplier w τ t) v
  auxiliary : ∀ t ∈ Icc 0 g.period, ∀ v : D,
    (ζ t).seminorm ((v : Lp ℝ 2 ν)-(I v : Lp ℝ 2 ν)) ≤
      Cζ*mesh*conformingParameterNorm hS hν hD (w.q t) (ρ.multiplier w τ t) v

/-- Both orders and their mesh-independent constants are derived, not fields. -/
theorem conformingWeightedApproximation_of_interpolation
    (I : D → X) (ζ : ℝ → BoundedMultiplier ν)
    (CI Cp CE C0 Cζ mesh : ℝ) (hCI : 0 ≤ CI) (hCp : 0 ≤ Cp)
    (H : ConformingInterpolationBounds hS hν hV hD hDV X hX g ρ w τ I ζ CI Cp CE C0 Cζ mesh) :
    Section4.WeightedApproximation hS hν hV hD hDV (conformingReconstruction V X hX)
      g ρ w τ ((CE+CI*Cp*Cζ)*mesh) ((1+Cp)*C0*mesh^2) where
  energy t ht v := by
    have hh := conformingProjector_energy_error V X hX
      (conformingWeightedSeminorm hS hν hV (w.q t) (ρ.multiplier w τ t))
      (ζ t) CI Cp hCI (H.auxiliary_projection t ht)
      (by simpa only [conformingWeightedSeminorm_apply hS hν hV (w.nonneg t)] using H.inverse t ht)
      (Submodule.inclusion hDV v) (I v)
    simp only [conformingWeightedSeminorm_apply hS hν hV (w.nonneg t)] at hh
    apply hh.trans
    have he := H.energy t ht v
    have hz := mul_le_mul_of_nonneg_left (H.auxiliary t ht v) (mul_nonneg hCI hCp)
    exact (add_le_add he hz).trans_eq (by ring)
  l2 t ht v := by
    have hh := conformingProjector_l2_error V X hX (ρ.multiplier w τ t) Cp
      (H.projection t ht) (Submodule.inclusion hDV v) (I v)
    apply hh.trans
    exact (mul_le_mul_of_nonneg_left (H.l2 t ht v) (by linarith : 0 ≤ 1+Cp)).trans_eq (by ring)

end Papers.arxiv_2610_02983.Physical
