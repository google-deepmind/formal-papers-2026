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

public import Papers.arxiv_2610_02983.Weights.InterpolatedFrozenSobolev
public import Papers.arxiv_2610_02983.Spatial.InterpolatedParameterGraph
public import Papers.arxiv_2610_02983.Spatial.LipschitzDomainParameterInterpolation

/-! The full continuous frozen R_{2m} graph on the original bounded
Lipschitz domain. This uses actual Bochner derivative-field norms and a.e.
operator-domain representatives; no weighted graph estimate is assumed. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {d m : ℕ} {S : Set (SpatialCoordinates d)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (hΩ : IsBoundedLipschitzDomain S F)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (b : CoerciveForm (Lp ℝ 2 (volume.restrict S)) W)
  (hD : b.domain ≤ sobolevSubspace d (2 * m) (volume.restrict S) S)
  (ρ : SpatialProfile (volume.restrict S)) (hρ : SmoothOnClosure ρ.value S)

include hρ
theorem lipschitz_weighted_frozen_sobolev_uniform (hm : 0 < m)
    (Creg Ccomm β τStar : ℝ) (hCcomm : 0 ≤ Ccomm) (hβ : 0 < β) (hτStar : 0 ≤ τStar)
    (hell : ∀ v : b.domain, ‖domainSobolevJet hΩ.isOpen
      (ae_restrict_mem hΩ.isOpen.measurableSet) hD v‖ ≤ Creg * ‖b.operator v‖) :
    ∃ L₀ δ K : ℝ, 1 ≤ L₀ ∧ 0 < δ ∧ 0 < K ∧
      ∀ (g : TimeGrid) (s extension : Orientation) (w : TimeWeight) (h : TimeWeightRegularity w g β)
        (L τ : ℝ), L₀ ≤ L → g.dt*w.max^2 ≤ δ → |τ| ≤ τStar →
        ∀ (hw : ∀ t, ∀ u : b.domain,
          (ρ.multiplier w τ t).map (u : Lp ℝ 2 (volume.restrict S)) ∈ b.domain)
          (hξ : ∀ t, ∀ u : b.domain,
            (ρ.neg.multiplier w (-τ) t).map (u : Lp ℝ 2 (volume.restrict S)) ∈ b.domain),
        (∀ t (v : b.domain), ‖allowedCommutatorPath b.operator ρ w τ hw hξ (fun _ => v) t‖ ≤
          Ccomm*∑ k : Fin (2*m), w.q t^(2*m-k.val)*
            ‖WeakSobolevJet.field k.castSucc (domainSobolevJet hΩ.isOpen
              (ae_restrict_mem hΩ.isOpen.measurableSet) hD v)‖) →
        ∀ p : b.PeriodicGraph g,
        let M := ρ.timeMap g w τ h.aestronglyMeasurable
        let μ := extension.frozenMultiplier g (fun i => (L*w.nodes g i)^(2*m))
        let J := fun t => domainSobolevJet hΩ.isOpen (ae_restrict_mem hΩ.isOpen.measurableSet) hD
          (p.toTrajectory.domainValue t)
        MemLp J 2 g.timeMeasure ∧
          ‖M p.derivative‖+WeakSobolevJet.spacetimeParameterNorm g w.q (ρ.multiplier w τ) J ≤
            K*‖M (b.evolution g s μ p)‖ := by
  have interpolation := boundedLipschitz_domain_parameter_interpolation hΩ hD
  exact b.interpolated_weighted_frozen_sobolev_uniform hΩ.isOpen hΩ.isBounded
    (ae_restrict_mem hΩ.isOpen.measurableSet) hD ρ hρ hm
    interpolation.choose Creg Ccomm β τStar interpolation.choose_spec.1 hCcomm hβ hτStar
    interpolation.choose_spec.2 hell
end Papers.arxiv_2610_02983.CoerciveForm
