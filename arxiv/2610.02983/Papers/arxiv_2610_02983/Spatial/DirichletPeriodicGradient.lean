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

public import Papers.arxiv_2610_02983.Continuous.PeriodicEnergyField
public import Papers.arxiv_2610_02983.Spatial.SmoothWeakGradientIdentity

/-! The genuine spatial gradient is a continuous Bochner field on the original weak periodic graph.
   -/
public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid)

/-- The continuous map extracting the spatial weak gradient of a periodic Dirichlet trajectory
in time `L²`. -/
@[expose]
def dirichletPeriodicGradient :
    (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g →L[ℝ]
      Lp (Lp (DerivativeFiber d 1) 2 (volume.restrict S)) 2 g.timeMeasure := by
  letI : NormedAddCommGroup (DirichletEnergy S) := (DirichletEnergy S).normedAddCommGroup
  letI : NormedSpace ℝ (DirichletEnergy S) := (DirichletEnergy S).normedSpace
  exact ((dirichletGradient S).compLpL 2 g.timeMeasure).comp
    ((boundedDirichletOriginalForm hS hd hb).model.periodicEnergy g)

theorem dirichletPeriodicGradient_ae
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) :
    dirichletPeriodicGradient hS hd hb g p =ᵐ[g.timeMeasure]
      (fun t => dirichletGradient S
        (Lp.instCoeFun.coe
          ((boundedDirichletOriginalForm hS hd hb).model.periodicEnergy g p) t)) := by
  let : NormedAddCommGroup (DirichletEnergy S) := (DirichletEnergy S).normedAddCommGroup
  let : NormedSpace ℝ (DirichletEnergy S) := (DirichletEnergy S).normedSpace
  exact (dirichletGradient S).coeFn_compLpL
    ((boundedDirichletOriginalForm hS hd hb).model.periodicEnergy g p)

theorem dirichletPeriodicGradient_smooth_norm
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g)
    {F : (ℝ × SpatialCoordinates d) → ℝ} (hF : ContDiff ℝ ∞ F)
    (htrace : ∀ t : Icc 0 g.period, p.val.1 t =ᵐ[volume.restrict S] (fun x => F (t,x))) :
    ∀ᵐ t ∂g.timeMeasure,
      (fun x => ‖dirichletPeriodicGradient hS hd hb g p t x‖^2) =ᵐ[volume.restrict S]
        (fun x => ‖gradient (fun y => F (t,y)) x‖^2) := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  filter_upwards [dirichletPeriodicGradient_ae hS hd hb g p,
    B.periodicEnergy_embed_ae g p,g.pathL2_ae p.val.1,ae_restrict_mem measurableSet_Ioo]
    with t hgrad henergy hpath ht
  let u : WeakSobolevJet d 1 (volume.restrict S) S :=
    SobolevHilbert.toJet (Lp.instCoeFun.coe (B.periodicEnergy g p) t).val
  have hu : WeakSobolevJet.value u=p.val.1 ⟨t,⟨ht.1.le,ht.2.le⟩⟩ := by
    change B.embed (Lp.instCoeFun.coe (B.periodicEnergy g p) t)=_
    exact henergy.trans (hpath.trans (g.clampPath_on p.val.1 t ⟨ht.1.le, ht.2.le⟩))
  have hv : WeakSobolevJet.value u =ᵐ[volume.restrict S] (fun x => F (t,x)) := by
    exact hu ▸ htrace ⟨t,⟨ht.1.le,ht.2.le⟩⟩
  rw [hgrad]
  exact WeakSobolevJet.gradient_norm_sq_eq_smooth hS hb u (hF.comp
      (contDiff_const.prodMk contDiff_id)) hv

end Papers.arxiv_2610_02983
