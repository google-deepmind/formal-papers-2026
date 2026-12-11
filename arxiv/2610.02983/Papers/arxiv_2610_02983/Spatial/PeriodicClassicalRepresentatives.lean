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

public import Papers.arxiv_2610_02983.Spatial.DirichletHeatContinuity
public import Papers.arxiv_2610_02983.Spatial.BoxSmoothHeatBothSigns

/-! Two-layer representatives of values, observations and the genuine oriented heat residual. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid)
  (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g)
  {F : (ℝ × SpatialCoordinates d) → ℝ}

theorem periodicGraph_value_classical_ae
    (htrace : ∀ t : Icc 0 g.period, p.path t =ᵐ[volume.restrict S] (fun x => F (t,x))) :
    ∀ᵐ t ∂g.timeMeasure, g.pathL2 p.path t =ᵐ[volume.restrict S] (fun x => F (t,x)) := by
  filter_upwards [g.pathL2_ae p.path,ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht,g.clampPath_on _ t ⟨hmem.1.le,hmem.2.le⟩]
  exact htrace ⟨t,⟨hmem.1.le,hmem.2.le⟩⟩

theorem periodicGraph_residual_classical_ae (ε : ℝ) (hF : ContDiff ℝ ∞ F)
    (hfields : ∀ᵐ t ∂g.timeMeasure,
      (p.derivative t =ᵐ[volume.restrict S] (fun x => smoothD (1, 0) F (t, x))) ∧
      (p.operatorImage t =ᵐ[volume.restrict S]
        (fun x => -directionalLap spaceTimeSpatialDirection F (t, x)))) :
    ∀ᵐ t ∂g.timeMeasure,
      (ε • p.derivative+p.operatorImage : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t
        =ᵐ[volume.restrict S] (fun x => spaceTimeOrientedHeat ε F (t,x)) := by
  filter_upwards [hfields,Lp.coeFn_add (ε • p.derivative) p.operatorImage,
    Lp.coeFn_smul ε p.derivative]
    with t hf ha hs
  rw [ha]
  simp only [Pi.add_apply,hs,Pi.smul_apply]
  filter_upwards [Lp.coeFn_add (ε • p.derivative t) (p.operatorImage t),
    Lp.coeFn_smul ε (p.derivative t), hf.left, hf.right]
    with x hadd hsmul hdt hA
  rw [hadd]
  simp only [Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul,hdt,hA,
    spaceTime_timeD hF,spaceTime_directionalLap hF]
  rfl

theorem periodicGraph_observation_classical_ae (W : Set (SpatialCoordinates d))
    (hW : MeasurableSet W)
    (htrace : ∀ t : Icc 0 g.period, p.path t =ᵐ[volume.restrict S] (fun x => F (t,x))) :
    ∀ᵐ t ∂g.timeMeasure,
      ((BoundedMultiplier.cutoff W hW).continuousLinearMap.compLp (g.pathL2 p.path)) t
        =ᵐ[volume.restrict S] (fun x => W.indicator (fun y => F (t,y)) x) := by
  filter_upwards [periodicGraph_value_classical_ae hS hd hb g p htrace,
    (BoundedMultiplier.cutoff W hW).continuousLinearMap.coeFn_compLp (g.pathL2 p.path)]
    with t hv ho
  rw [ho]
  filter_upwards [(BoundedMultiplier.cutoff W hW).map_ae (g.pathL2 p.path t),hv] with x hx hval
  change (BoundedMultiplier.cutoff W hW).map (g.pathL2 p.path t) x=_
  rw [hx,hval]
  by_cases hw : x ∈ W <;> simp [BoundedMultiplier.cutoff,hw]

end Papers.arxiv_2610_02983
