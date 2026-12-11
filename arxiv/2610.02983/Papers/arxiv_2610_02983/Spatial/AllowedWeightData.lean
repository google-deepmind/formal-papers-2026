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

public import Papers.arxiv_2610_02983.Weights.InterpolatedFrozenGraph

/-! Original A2/A3 at one actual allowed weight. This package contains no
graph or error conclusion. Positive and inverse weights are supplied separately
when an adjoint argument needs both, as required by the manuscript. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
  {V D : Submodule ℝ (Lp ℝ 2 ν)} (hV : V ≤ sobolevSubspace d m ν S)
  (hD : D ≤ sobolevSubspace d (2 * m) ν S) (a : V → V → ℝ) (A : D →ₗ[ℝ] Lp ℝ 2 ν)

/-- The form and operator domain preservation properties of the weight, inverse preservation of
the operator domain, and the weighted coercivity and commutator estimates. -/
structure AllowedWeightData (ρ : SpatialProfile ν) (w : TimeWeight) (τ c C Ccomm : ℝ) : Prop where
  form_preserving : ∀ t (v : V), (ρ.multiplier w τ t).map (v : Lp ℝ 2 ν) ∈ V
  domain_preserving : ∀ t (u : D), (ρ.multiplier w τ t).map (u : Lp ℝ 2 ν) ∈ D
  inverse_preserving : ∀ t (u : D), (ρ.neg.multiplier w (-τ) t).map (u : Lp ℝ 2 ν) ∈ D
  coercive : ∀ t (v : V), c*(conformingWeightedNorm hS hν hV (w.q t) (ρ.multiplier w τ t) v)^2 -
    C*(w.q t^m*(ρ.multiplier w τ t).seminorm (v : Lp ℝ 2 ν))^2 ≤
      a v (conformingWeight (ρ.multiplier w τ t) (form_preserving t)
        (conformingWeight (ρ.multiplier w τ t) (form_preserving t) v))
  commutator : ∀ t (v : D),
    ‖allowedCommutatorPath A ρ w τ domain_preserving inverse_preserving (fun _ => v) t‖ ≤
      Ccomm*∑ k : Fin (2*m), w.q t^(2*m-k.val)*
        ‖WeakSobolevJet.field k.castSucc (domainSobolevJet hS hν hD v)‖
end Papers.arxiv_2610_02983
