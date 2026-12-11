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

public import Papers.arxiv_2610_02983.Spatial.IntervalHeatEnergies
public import Papers.arxiv_2610_02983.Spatial.DirichletCommutatorIdentity
public import Papers.arxiv_2610_02983.Continuous.PeriodicGraphEquivalence

/-! Exact identities with the original weak trajectory's values, derivatives,
   operator and weak spatial jet. -/
public noncomputable section

open MeasureTheory Set Filter
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid)
  (u : PeriodicWeakTrajectory g (boundedDirichletOriginalForm hS hd hb).model.domain
    (boundedDirichletOriginalForm hS hd hb).model.operator)

theorem dirichletTrajectory_gradient_ae :
    dirichletPeriodicGradient hS hd hb g u.toPeriodicGraph =ᵐ[g.timeMeasure]
      (fun t => WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb (u.domainValue t))) := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  filter_upwards [dirichletPeriodicGradient_ae hS hd hb g u.toPeriodicGraph,
    B.periodicEnergy_embed_ae g u.toPeriodicGraph,u.tracePathL2_ae,u.domainValue_ae]
    with t hg he hv hdv
  have hj : SobolevHilbert.toJet (Lp.instCoeFun.coe (B.periodicEnergy g u.toPeriodicGraph) t).val =
      dirichletDomainJet hS hd hb (u.domainValue t) := by
    apply WeakSobolevJet.value_injective hS (ae_restrict_mem hS.measurableSet)
    exact he.trans (hv.trans (hdv.symm.trans (dirichletDomainJet_value hS hd hb
        (u.domainValue t)).symm))
  exact hg.trans (congrArg (WeakSobolevJet.field 1) hj)

include u in
theorem dirichletTrajectory_gradient_memLp :
    MemLp (fun t => WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb
        (u.domainValue t))) 2 g.timeMeasure :=
  (Lp.memLp (dirichletPeriodicGradient hS hd hb g u.toPeriodicGraph)).ae_eq
    (dirichletTrajectory_gradient_ae hS hd hb g u)

theorem dirichletIntervalHeatLeft_trajectory (ρ : SpatialProfile (volume.restrict S)) (q : ℝ → ℝ) :
    dirichletIntervalHeatLeft hS hd hb g ρ q u.toPeriodicGraph=
      timeSq g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm) u.value+
      timeSq g q 1 (fun t => (ρ.expMultiplier (q t)).seminorm)
        (fun t => WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb (u.domainValue t))) := by
  unfold dirichletIntervalHeatLeft
  exact congrArg₂ (fun x y : ℝ => x+y)
    (timeSq_congr_ae g q 3 _ u.tracePathL2_ae)
    (timeSq_congr_ae g q 1 _ (dirichletTrajectory_gradient_ae hS hd hb g u))

theorem dirichletIntervalHeatRight_trajectory (ρ : SpatialProfile (volume.restrict S)) (q : ℝ → ℝ)
    (ε : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W) :
    dirichletIntervalHeatRight hS hd hb g ρ q ε W hW u.toPeriodicGraph=
      timeSq g q 0 (fun t => (ρ.expMultiplier (q t)).seminorm)
        (fun t => ε • u.derivative t+(boundedDirichletOriginalForm hS hd hb).model.operator
            (u.domainValue t))+
      timeSq g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm)
        (fun t => (BoundedMultiplier.cutoff W hW).map (u.value t)) := by
  let p := u.toPeriodicGraph
  let V := Lp ℝ 2 (volume.restrict S)
  let cutoff : V →L[ℝ] V := (BoundedMultiplier.cutoff W hW).continuousLinearMap
  have hr : (ε • p.derivative+p.operatorImage : Lp V 2 g.timeMeasure) =ᵐ[g.timeMeasure]
      (fun t => ε • u.derivative t+(boundedDirichletOriginalForm hS hd hb).model.operator
          (u.domainValue t)) := by
    filter_upwards [Lp.coeFn_add (ε • p.derivative) p.operatorImage, Lp.coeFn_smul ε p.derivative,
      u.derivative_L2.coeFn_toLp, u.operator_L2.coeFn_toLp] with t ha hs hdtime hop
    exact ha.trans (congrArg₂ (· + ·) (hs.trans (congrArg (ε • ·) hdtime)) hop)
  have ho : cutoff.compLp (g.pathL2 p.path) =ᵐ[g.timeMeasure]
      (fun t => (BoundedMultiplier.cutoff W hW).map (u.value t)) := by
    filter_upwards [cutoff.coeFn_compLp (g.pathL2 p.path), u.tracePathL2_ae] with t ht hv
    exact ht.trans (congrArg cutoff hv)
  exact congrArg₂ (· + ·)
    (timeSq_congr_ae g q 0 (fun t => (ρ.expMultiplier (q t)).seminorm) hr)
    (timeSq_congr_ae g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm) ho)

end Papers.arxiv_2610_02983
