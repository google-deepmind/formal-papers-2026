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

public import Papers.arxiv_2610_02983.Control.TensorAdjointPairing

/-! The pivot mass and bounded control, gradient and original product-potential load in the true
   energy space. -/
public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology BigOperators NNReal ContDiff
namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The mass operator on the Dirichlet energy space, given by the adjoint of the value embedding
composed with that embedding. -/
@[expose]
def dirichletTimeMass (S : Set (SpatialCoordinates d)) (hS : IsOpen S) :
    DirichletEnergyState S →L[ℝ] DirichletEnergyState S := by
  letI := dirichletEnergyState_complete hS
  exact (dirichletStateValue S).adjoint.comp (dirichletStateValue S)

/-- The physical load obtained by moving the potential through the Bochner product isometry
for the indicated s-finite spatial measure. -/
@[expose] def dirichletTimeLoadOfSFinite (T : ℝ) (hS : IsOpen S)
    (hμ : SFinite (volume.restrict S))
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)))
    (Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)))
    (U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))) :
    Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)) := by
  letI := dirichletEnergyState_complete hS
  let E := (dirichletStateValue S).compLpL 2 (volume.restrict (Ioc 0 T))
  let G := (dirichletStateGradient S).compLpL 2 (volume.restrict (Ioc 0 T))
  let J := (@bochnerL2ProductIsometry _ _ _ _ (volume.restrict (Ioc 0 T))
    (volume.restrict S) _ hμ).toContinuousLinearMap
  exact E.adjoint U-G.adjoint (G Y)-E.adjoint (J.adjoint (b.map (J (E Y))))

/-- The Dirichlet energy-space load obtained from the forcing by subtracting the gradient and
potential contributions of the state. -/
@[expose] def dirichletTimeLoad (T : ℝ) (hS : IsOpen S)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)))
    (Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)))
    (U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))) :
    Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)) :=
  dirichletTimeLoadOfSFinite T hS inferInstance b Y U

attribute [local irreducible] timeTensor bochnerL2ProductIsometry

theorem dirichletTimeMass_pairing (T : ℝ) (hS : IsOpen S)
    (Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)))
    (w : DirichletEnergyState S) (f : Lp ℝ 2 (volume.restrict (Ioc 0 T))) :
    inner ℝ ((dirichletTimeMass S hS).compLpL 2 (volume.restrict (Ioc 0 T)) Y) (timeTensor T w f)=
      inner ℝ ((dirichletStateValue S).compLpL 2 (volume.restrict (Ioc 0 T)) Y)
        (timeTensor T (dirichletStateValue S w) f) := by
  let := dirichletEnergyState_complete hS
  refine (L2.inner_def _ _).trans (Eq.trans ?_ (L2.inner_def _ _).symm)
  apply integral_congr_ae
  filter_upwards [(dirichletTimeMass S hS).coeFn_compLpL Y,
    (dirichletStateValue S).coeFn_compLpL Y,timeTensor_ae T w f,
    timeTensor_ae T (dirichletStateValue S w) f] with t ht he hw hv
  simp only [ht,he,hw,hv,real_inner_smul_right]
  congr 1
  exact (dirichletStateValue S).adjoint_inner_left w (dirichletStateValue S (Y t))


theorem dirichletTimeLoad_pairing (T : ℝ) (hS : IsOpen S)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)))
    (Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)))
    (U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T)))
    (w : DirichletEnergyState S) (f : Lp ℝ 2 (volume.restrict (Ioc 0 T))) :
    let Yv := (dirichletStateValue S).compLpL 2 (volume.restrict (Ioc 0 T)) Y;
    let Yg := (dirichletStateGradient S).compLpL 2 (volume.restrict (Ioc 0 T)) Y;
    inner ℝ (dirichletTimeLoad T hS b Y U) (timeTensor T w f)=
      inner ℝ U (timeTensor T (dirichletStateValue S w) f)-
      inner ℝ Yg (timeTensor T (dirichletStateGradient S w) f)-
      inner ℝ (b.map (bochnerL2ProductIsometry Yv))
        (bochnerL2ProductIsometry (timeTensor T (dirichletStateValue S w) f)) := by
  let := dirichletEnergyState_complete hS
  dsimp only [dirichletTimeLoad, dirichletTimeLoadOfSFinite]
  simp only [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,timeTensor_map,
    LinearIsometry.coe_toContinuousLinearMap]


end Papers.arxiv_2610_02983
