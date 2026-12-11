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

public import Papers.arxiv_2610_02983.Weights.WeightedGraphRemainder
public import Papers.arxiv_2610_02983.Weights.ClosureWeakTrajectory
public import Papers.arxiv_2610_02983.Continuous.PeriodicGraphEquivalence

/-! The weighted graph representative required by the remainder estimate is
constructed from the original one-way elliptic regularity and A2. Neither a
weighted graph estimate nor all-time operator-domain membership is assumed. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {d n : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
  (hνS : ∀ᵐ x ∂ν, x ∈ S)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (b : CoerciveForm (Lp ℝ 2 ν) V) (hD : b.domain ≤ sobolevSubspace d n ν S)
  (ρ : SpatialProfile ν) (hρ : SmoothOnClosure ρ.value S)

include hbounded hρ in
/-- Actual weak multiplication followed by the proved periodic graph equivalence. -/
theorem exists_weighted_graph {g : TimeGrid} {w : TimeWeight} {β : ℝ}
    (h : TimeWeightRegularity w g β) (τ : ℝ)
    (hw : ∀ t (u : b.domain), (ρ.multiplier w τ t).map (u : Lp ℝ 2 ν) ∈ b.domain)
    (hξ : ∀ t (u : b.domain), (ρ.neg.multiplier w (-τ) t).map (u : Lp ℝ 2 ν) ∈ b.domain)
    {C Creg : ℝ} (hC : 0 ≤ C)
    (hell : ∀ v : b.domain, ‖domainSobolevJet hS hνS hD v‖ ≤ Creg * ‖b.operator v‖)
    (hA2 : ∀ t (v : b.domain), ‖allowedCommutatorPath b.operator ρ w τ hw hξ (fun _ => v) t‖ ≤
      C*∑ k : Fin n, w.q t ^ (n-k.val)*
        ‖WeakSobolevJet.field k.castSucc (domainSobolevJet hS hνS hD v)‖)
    (p : b.PeriodicGraph g) :
    ∃ q : b.PeriodicGraph g,
      let M := ρ.timeMap g w τ h.aestronglyMeasurable
      let B := (ρ.memLp_logDerivativeAction h τ (Lp.memLp (g.pathL2 q.path))).toLp
        (fun t => ρ.logDerivativeAction h τ t (g.pathL2 q.path t))
      g.pathL2 q.path = M (g.pathL2 p.path) ∧ q.derivative = B + M p.derivative := by
  obtain ⟨v,hv,hd,_⟩ := PeriodicWeakTrajectory.exists_closure_weighted_trajectory
    hS hbounded hνS hD b b.operator b.operator_isAssociated ρ hρ h τ hw hξ
    hC hell hA2 p.toTrajectory
  let q := v.toPeriodicGraph
  refine ⟨q,?_,?_⟩
  · apply Lp.ext
    filter_upwards [v.tracePathL2_ae, ρ.timeMap_ae g w τ h.aestronglyMeasurable (g.pathL2 p.path),
      g.pathL2_ae p.path] with t h1 h2 h3
    change g.pathL2 q.path t = v.value t at h1
    rw [h1,h2,h3,hv]
    rfl
  · apply Lp.ext
    let B := (ρ.memLp_logDerivativeAction h τ (Lp.memLp (g.pathL2 q.path))).toLp
      (fun t => ρ.logDerivativeAction h τ t (g.pathL2 q.path t))
    filter_upwards [v.derivative_L2.coeFn_toLp, v.tracePathL2_ae,
      (ρ.memLp_logDerivativeAction h τ (Lp.memLp (g.pathL2 q.path))).coeFn_toLp,
      ρ.timeMap_ae g w τ h.aestronglyMeasurable p.derivative,
      Lp.coeFn_add B (ρ.timeMap g w τ h.aestronglyMeasurable p.derivative)] with t h1 h2 h3 h4 h5
    change q.derivative t = v.derivative t at h1
    change g.pathL2 q.path t = v.value t at h2
    change B t = ρ.logDerivativeAction h τ t (g.pathL2 q.path t) at h3
    simp only [Pi.add_apply] at h5
    change q.derivative t = (B + ρ.timeMap g w τ h.aestronglyMeasurable p.derivative) t
    rw [h1,h5,h3,h4,h2,hd,hv]
    rfl

include hbounded hρ in
/-- The weighted frozen graph bound with its real spatial commutator remainder.
The weighted weak graph and its domain regularity are constructed, not assumed. -/
theorem exists_weighted_frozen_graph_remainder_uniform (m : ℕ) (hm : 0 < m)
    (β τStar : ℝ) (hβ : 0 < β) (hτStar : 0 ≤ τStar) :
    ∃ L₀ δ : ℝ, 1 ≤ L₀ ∧ 0 < δ ∧
      ∀ (g : TimeGrid) (s extension : Orientation) (w : TimeWeight)
        (h : TimeWeightRegularity w g β) (L τ : ℝ),
        L₀ ≤ L → g.dt*w.max^2 ≤ δ → |τ| ≤ τStar →
        ∀ (hw : ∀ t (u : b.domain), (ρ.multiplier w τ t).map (u : Lp ℝ 2 ν) ∈ b.domain)
          (hξ : ∀ t (u : b.domain), (ρ.neg.multiplier w (-τ) t).map (u : Lp ℝ 2 ν) ∈ b.domain)
          (C Creg : ℝ), 0 ≤ C →
          (∀ v : b.domain, ‖domainSobolevJet hS hνS hD v‖ ≤ Creg*‖b.operator v‖) →
          (∀ t (v : b.domain), ‖allowedCommutatorPath b.operator ρ w τ hw hξ (fun _ => v) t‖ ≤
            C*∑ k : Fin n, w.q t^(n-k.val)*
              ‖WeakSobolevJet.field k.castSucc (domainSobolevJet hS hνS hD v)‖) →
          ∀ p : b.PeriodicGraph g, ∃ q : b.PeriodicGraph g,
            let M := ρ.timeMap g w τ h.aestronglyMeasurable
            let μ := extension.frozenMultiplier g (fun i => (L*w.nodes g i)^(2*m))
            g.pathL2 q.path = M (g.pathL2 p.path) ∧
              ‖M p.derivative‖ + ‖M p.operatorImage‖ + ‖μ.map (M (g.pathL2 p.path))‖ ≤
                30*(‖M (b.evolution g s μ p)‖ + ‖q.operatorImage - M p.operatorImage‖) := by
  have hremainder := b.weighted_frozen_graph_remainder_uniform ρ m hm β τStar hβ hτStar
  let L₀ := hremainder.choose
  let δ := hremainder.choose_spec.choose
  have hL := hremainder.choose_spec.choose_spec.1
  have hδ := hremainder.choose_spec.choose_spec.2.1
  have hgraph := hremainder.choose_spec.choose_spec.2.2
  refine ⟨L₀,δ,hL,hδ,?_⟩
  intro g s extension w h L τ hLL hmesh hτ hw hξ C Creg hC hell hA2 p
  have hexists := b.exists_weighted_graph hS hbounded hνS hD ρ hρ
    h τ hw hξ hC hell hA2 p
  let q := hexists.choose
  have hv := hexists.choose_spec.1
  have hd := hexists.choose_spec.2
  exact ⟨q,hv,hgraph g s extension w h L τ hLL hmesh hτ p q hv hd⟩

end Papers.arxiv_2610_02983.CoerciveForm
