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

public import Papers.arxiv_2610_02983.Spatial.SecondOrderWeightData
public import Papers.arxiv_2610_02983.Continuous.WeightedTemporalDuality

/-! Closed order-dt allowed-weight temporal L² error for m=1, with the actual
Euler and frozen continuous solutions. The adjoint is constructed, not assumed.
The same thresholds handle all periods, grids, states and both orientations. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν] [SFinite ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
  (hν : ∀ᵐ x ∂ν, x ∈ S)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  (b : CoerciveForm (Lp ℝ 2 ν) W)
  {V : Submodule ℝ (Lp ℝ 2 ν)} (hV : V ≤ sobolevSubspace d 1 ν S) (hDV : b.domain ≤ V)
  (hD : b.domain ≤ sobolevSubspace d 2 ν S)
  (a : V → V → ℝ)
  (htest : ∀ u : b.domain, ∀ v : V,
    a (b.domain.inclusion hDV u) v = inner ℝ (b.operator u) (v : Lp ℝ 2 ν))
  (ρ : SpatialProfile ν) (hρ : SmoothOnClosure ρ.value S)

include hbounded hρ htest
theorem secondOrder_weighted_temporal_l2_uniform (c C Ccomm β τStar : ℝ)
    (hc : 0 < c) (hCcomm : 0 ≤ Ccomm) (hβ : 0 < β) (hτStar : 0 ≤ τStar) :
    ∃ L₀ δ : ℝ, 1 ≤ L₀ ∧ 0 < δ ∧
      ∀ (g : TimeGrid) (s : Orientation) (w : TimeWeight) (h : TimeWeightRegularity w g β)
        (L τ : ℝ), L₀ ≤ L → g.dt*w.max^2 ≤ δ → |τ| ≤ τStar →
        SecondOrderWeightData hS hν hV hD a b.operator ρ w τ c C Ccomm →
        SecondOrderWeightData hS hν hV hD a b.operator ρ.neg w (-τ) c C Ccomm →
        ∀ Creg : ℝ, (∀ v : b.domain, ‖domainSobolevJet hS hν hD v‖ ≤ Creg*‖b.operator v‖) →
        ∀ f : g.Sequence (Lp ℝ 2 ν),
        let μ := fun i => (L*w.nodes g i)^2
        let hμ : ∀ i, 0 ≤ μ i := fun _i => sq_nonneg _
        let u := fun i => (b.eulerSolution g s μ hμ f i : Lp ℝ 2 ν)
        ∃ p : b.PeriodicGraph g,
          b.evolution g s (s.frozenMultiplier g μ) p = s.extensionLp g f ∧
          ‖ρ.timeMap g w τ h.aestronglyMeasurable (g.pathL2 p.val.1 - s.extensionLp g u)‖ ≤
            2160*g.dt*g.l2Norm (ρ.nodeMap g w τ f) := by
  have hExistsL₁Andδ₁ := b.secondOrder_weighted_euler_graph_uniform
    hS hbounded hν hV hDV hD a htest ρ hρ c C Ccomm β τStar hc hCcomm hβ hτStar
  let L₁ := hExistsL₁Andδ₁.choose
  let δ₁ := hExistsL₁Andδ₁.choose_spec.choose
  have hL₁ := hExistsL₁Andδ₁.choose_spec.choose_spec.1
  have hδ₁ := hExistsL₁Andδ₁.choose_spec.choose_spec.2.1
  have hEuler := hExistsL₁Andδ₁.choose_spec.choose_spec.2.2
  have hExistsL₂Andδ₂ := b.secondOrder_weighted_frozen_graph_uniform
    hS hbounded hν hV hDV hD a htest ρ.neg hρ.neg c C Ccomm β τStar hc hCcomm hβ hτStar
  let L₂ := hExistsL₂Andδ₂.choose
  let δ₂ := hExistsL₂Andδ₂.choose_spec.choose
  have hL₂ := hExistsL₂Andδ₂.choose_spec.choose_spec.1
  have hδ₂ := hExistsL₂Andδ₂.choose_spec.choose_spec.2.1
  have hAdj := hExistsL₂Andδ₂.choose_spec.choose_spec.2.2
  obtain ⟨δ₃,hδ₃,hdual⟩ := b.weighted_temporal_duality_uniform ρ β τStar hβ hτStar
  refine ⟨max L₁ L₂,min δ₁ (min δ₂ δ₃),hL₁.trans (le_max_left _ _),
    lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
  intro g s w h L τ hL hmesh hτ pos inv Creg hell f μ hμ u
  obtain ⟨p,q,hp,hq,herror⟩ := hdual g s w h
    (hmesh.trans ((min_le_right _ _).trans (min_le_right _ _))) τ hτ μ hμ f
  refine ⟨p,hp,?_⟩
  let M := ρ.timeMap (E := ℝ) g w τ h.aestronglyMeasurable
  let I := ρ.neg.timeMap (E := ℝ) g w (-τ) h.aestronglyMeasurable
  let e := g.pathL2 p.val.1 - s.extensionLp g u
  let fN := g.l2Norm (ρ.nodeMap g w τ f)
  have hDu : g.weightedNorm (fun i => (ρ.multiplier w τ (g.nodeTime i)).seminorm)
      (s.difference g u) ≤ 12*fN := by
    have he := hEuler g s w h L τ ((le_max_left _ _).trans hL)
      (hmesh.trans (min_le_left _ _)) hτ
      (fun i => pos.form_preserving (g.nodeTime i)) (fun i => pos.domain_preserving (g.nodeTime i))
      (fun i => pos.inverse_preserving (g.nodeTime i))
      (fun i => pos.coercive (g.nodeTime i)) (fun i => pos.commutator (g.nodeTime i))
      (b.eulerSolution g s μ hμ f)
    have hr : b.eulerResidual g s μ (b.eulerSolution g s μ hμ f) = f :=
      funext (b.eulerSolution_equation g s μ hμ f)
    change _ ≤ 12*g.l2Norm (ρ.nodeMap g w τ (b.eulerResidual g s μ (b.eulerSolution g s μ hμ f)))
        at he
    rw [hr] at he
    rw [← ρ.nodeMap_l2Norm g w τ]
    change g.l2Norm (ρ.nodeMap g w τ (s.difference g u)) ≤ 12*fN
    linarith [g.l2Norm_nonneg (ρ.nodeMap g w τ (fun i => b.operator
        (b.eulerSolution g s μ hμ f i))),
      g.l2Norm_nonneg (fun i => μ i • ρ.nodeMap g w τ u i)]
  have hY : ‖I q.derivative‖ ≤ 60*‖M e‖ := by
    have he := hAdj g s.opposite s w h L (-τ) ((le_max_right _ _).trans hL)
      (hmesh.trans ((min_le_right _ _).trans (min_le_left _ _))) (by simpa only [abs_neg] using hτ)
      inv.form_preserving inv.domain_preserving inv.inverse_preserving inv.coercive inv.commutator
          Creg hell q
    have hcancel : I (b.evolution g s.opposite (s.frozenMultiplier g μ) q) = M e := by
      rw [hq]
      exact ρ.inverse_timeMap_left g w τ h.aestronglyMeasurable (M e)
    change ‖I q.derivative‖+‖I q.operatorImage‖+
      ‖(s.frozenMultiplier g μ).map (I (g.pathL2 q.path))‖ ≤
      60*‖I (b.evolution g s.opposite (s.frozenMultiplier g μ) q)‖ at he
    rw [hcancel] at he
    linarith [norm_nonneg (I q.operatorImage),norm_nonneg ((s.frozenMultiplier g μ).map (I
        (g.pathL2 q.path)))]
  change ‖M e‖ ≤ 2160*g.dt*fN
  change ‖M e‖^2 ≤ (3*g.dt*g.weightedNorm
    (fun i => (ρ.multiplier w τ (g.nodeTime i)).seminorm)
      (s.difference g u))*‖I q.derivative‖ at herror
  have he : ‖M e‖^2 ≤ (2160*g.dt*fN)*‖M e‖ := by
    apply herror.trans
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left hDu (show 0 ≤ 3*g.dt by positivity [g.dt_pos]))
      hY (norm_nonneg _) (by dsimp [fN]; positivity [g.dt_pos,g.l2Norm_nonneg (ρ.nodeMap g w τ f)])
    nlinarith only [hb]
  by_cases hz : ‖M e‖ = 0
  · rw [hz]
    dsimp [fN]
    positivity [g.dt_pos,g.l2Norm_nonneg (ρ.nodeMap g w τ f)]
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
      (by simpa only [pow_two] using he)
end Papers.arxiv_2610_02983.CoerciveForm
