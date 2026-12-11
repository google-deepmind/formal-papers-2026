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

public import Papers.arxiv_2610_02983.Control.GalerkinTestTimeBound

/-! The actual original test operator supplies every N4 property except the
spatial superapproximation estimate, which remains explicit. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
  {V : Submodule ℝ (Lp ℝ 2 ν)} (hV : V ≤ sobolevSubspace d m ν S)
  (X : Submodule ℝ (Lp ℝ 2 ν)) [CompleteSpace X] (hX : X ≤ V)
  (g : TimeGrid) (ρ : SpatialProfile ν) (w : TimeWeight)

/-- N4's original spatial superapproximation, for the specified Pi_X(sigma²z),
not an arbitrary test map. No temporal property is an input. -/
@[expose]
def GalerkinSuperapprox (τ Csuper mesh : ℝ) : Prop :=
  ∀ t ∈ Icc 0 g.period,
    ∀ hw : ∀ v : V, (ρ.multiplier w τ t).map (v : Lp ℝ 2 ν) ∈ V, ∀ z : X,
    conformingWeightedNorm hS hν hV (w.q t) (ρ.neg.multiplier w (-τ) t)
      (X.inclusion hX (galerkinWeightedTest X ρ w τ t z)-
        conformingWeight (ρ.multiplier w τ t) hw
          (conformingWeight (ρ.multiplier w τ t) hw (X.inclusion hX z))) ≤
      (Csuper*mesh*w.max)*conformingWeightedNorm hS hν hV (w.q t)
        (ρ.multiplier w τ t) (X.inclusion hX z)

/-- The Galerkin weighted test operators, their time derivatives and their superapproximation
estimates for the conforming reconstruction. -/
@[expose]
def galerkinWeightedTestData {β : ℝ} (h : TimeWeightRegularity w g β)
    (τStar τ Csuper mesh : ℝ) (hτ : |τ| ≤ τStar)
    (hs : GalerkinSuperapprox hS hν hV X hX g ρ w τ Csuper mesh) :
    Section4.WeightedTest hS hν hV (conformingReconstruction V X hX)
      g ρ w τ (2*β*(τStar+ρ.bound)) Csuper mesh where
  op t := (galerkinWeightedTest X ρ w τ t).toLinearMap
  derivative t := (galerkinWeightedTestDerivative X ρ w h τ t).toLinearMap
  endpoint := congrArg ContinuousLinearMap.toLinearMap (galerkinWeightedTest_endpoint X ρ w h τ)
  hasDeriv z _ ht := galerkinWeightedTest_hasDeriv X ρ w h τ z ht
  symmetric t _ := galerkinWeightedTest_symmetric X ρ w τ t
  nonneg t _ := galerkinWeightedTest_nonneg X ρ w τ t
  time_bound z _ ht := galerkinWeightedTest_time_bound_uniform X ρ w h τStar τ hτ ht z
  superapprox := hs

end Papers.arxiv_2610_02983.Physical
