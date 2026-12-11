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
public import Papers.arxiv_2610_02983.Spatial.WeakTrajectoryHeatEnergies
public import Papers.arxiv_2610_02983.Continuous.HarmonicGraphFields
/-! The four actual Bochner fields of a harmonic original Dirichlet graph. -/
public noncomputable section

open MeasureTheory Set Filter
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid) (j : ℤ)
  (x y : (boundedDirichletOriginalForm hS hd hb).model.operatorGraph)

section
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (B : CoerciveForm H V) (g : TimeGrid) (j : ℤ) (x y : B.operatorGraph)

private theorem harmonicGraphValueLp :
    g.pathL2 (B.harmonicGraph g j x y).path=g.harmonicLp j (B.graphH x) (B.graphH y) := by
  apply Lp.ext
  filter_upwards [g.pathL2_ae (B.harmonicGraph g j x y).path,
    g.harmonicLp_ae j (B.graphH x) (B.graphH y),ae_restrict_mem measurableSet_Ioo]
    with t h1 h2 ht
  rw [h1,g.clampPath_on _ t ⟨ht.1.le,ht.2.le⟩,B.harmonicGraph_trace,h2]

private theorem harmonicGraphDerivativeLp :
    (B.harmonicGraph g j x y).derivative=
      g.harmonicLp j (g.angularFrequency j • B.graphH y) (-g.angularFrequency j • B.graphH x) := by
  apply Lp.ext
  filter_upwards [B.harmonicGraph_derivative_ae g j x y,
    g.harmonicLp_ae j (g.angularFrequency j • B.graphH y) (-g.angularFrequency j • B.graphH x)]
    with t h1 h2
  rw [h1,h2]
  simp only [harmonicDerivative,harmonicValue,smul_smul]
  module

end

theorem dirichlet_harmonic_value_Lp :
    let B := (boundedDirichletOriginalForm hS hd hb).model
    g.pathL2 (B.harmonicGraph g j x y).path=g.harmonicLp j (B.graphH x) (B.graphH y) := by
  exact harmonicGraphValueLp (boundedDirichletOriginalForm hS hd hb).model g j x y

theorem dirichlet_harmonic_derivative_Lp :
    let B := (boundedDirichletOriginalForm hS hd hb).model
    (B.harmonicGraph g j x y).derivative=
      g.harmonicLp j (g.angularFrequency j • B.graphH y) (-g.angularFrequency j • B.graphH x) := by
  exact harmonicGraphDerivativeLp (boundedDirichletOriginalForm hS hd hb).model g j x y

theorem dirichlet_harmonic_operator_Lp :
    let B := (boundedDirichletOriginalForm hS hd hb).model
    (B.harmonicGraph g j x y).operatorImage=g.harmonicLp j (B.graphA x) (B.graphA y) := by
  intro B
  exact Lp.ext ((B.harmonicGraph_operator_ae g j x y).trans (g.harmonicLp_ae j _ _).symm)

theorem dirichlet_harmonic_gradient_Lp :
    let B := (boundedDirichletOriginalForm hS hd hb).model
    dirichletPeriodicGradient hS hd hb g (B.harmonicGraph g j x y)=
      g.harmonicLp j (WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb (B.graphDomain x)))
        (WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb (B.graphDomain y))) := by
  intro B
  let X := dirichletDomainJet hS hd hb (B.graphDomain x)
  let Y := dirichletDomainJet hS hd hb (B.graphDomain y)
  have hg := dirichletTrajectory_gradient_ae hS hd hb g
    (B.harmonicTrajectory g j (B.graphDomain x) (B.graphDomain y))
  apply Lp.ext
  filter_upwards [hg,g.harmonicLp_ae j (WeakSobolevJet.field 1 X) (WeakSobolevJet.field 1 Y)]
    with t hgrad hfield
  let a := Real.cos (g.angularFrequency j*t)
  let b := Real.sin (g.angularFrequency j*t)
  have hj : dirichletDomainJet hS hd hb
      (B.harmonicDomain (g.angularFrequency j) (B.graphDomain x)
        (B.graphDomain y) t)=a • X+b • Y := by
    apply WeakSobolevJet.value_injective hS (ae_restrict_mem hS.measurableSet)
    rw [dirichletDomainJet_value]
    change harmonicValue (g.angularFrequency j) (B.graphH x) (B.graphH y) t=
      WeakSobolevJet.valueCLM (a • X+b • Y)
    simp only [map_add,map_smul,WeakSobolevJet.valueCLM_apply,X,Y,dirichletDomainJet_value]
    rfl
  change dirichletPeriodicGradient hS hd hb g
    (B.harmonicTrajectory g j (B.graphDomain x) (B.graphDomain y)).toPeriodicGraph t=
      g.harmonicLp j (WeakSobolevJet.field 1 X) (WeakSobolevJet.field 1 Y) t
  rw [hgrad,hfield]
  change WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb
    (domainRepresentative B.domain (harmonicValue (g.angularFrequency j)
      (B.graphDomain x : Lp ℝ 2 (volume.restrict S))
        (B.graphDomain y : Lp ℝ 2 (volume.restrict S))) t))=_
  rw [B.harmonicDomain_representative,hj]
  change (WeakSobolevJet.fieldCLM 1) (a • X+b • Y)=_
  simp only [map_add,map_smul]
  rfl

end Papers.arxiv_2610_02983
