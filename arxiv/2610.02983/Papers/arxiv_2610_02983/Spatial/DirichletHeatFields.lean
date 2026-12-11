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
public import Papers.arxiv_2610_02983.Spatial.SubdomainWeightedExtension
public import Papers.arxiv_2610_02983.Spatial.DirichletHeatContinuity
/-! Actual values, weak time derivatives, operator values and weak spatial gradients in a common L²
   product. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The time L² product of state, time derivative, operator value and spatial gradient fields. -/
abbrev DirichletHeatFields (S : Set (SpatialCoordinates d)) (g : TimeGrid) :=
  Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure ×
  Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure ×
  Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure ×
  Lp (Lp (DerivativeFiber d 1) 2 (volume.restrict S)) 2 g.timeMeasure

/-- Extracts the state, time derivative, operator value and gradient from the periodic graph. -/
@[expose]
def dirichletHeatFields {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
    (hb : Bornology.IsBounded S) (g : TimeGrid) :
    (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g →L[ℝ] DirichletHeatFields S g :=
  let B := (boundedDirichletOriginalForm hS hd hb).model
  (g.fieldsValue.comp (B.periodicGraphSubmodule g).subtypeL).prod
    ((g.fieldsDerivative.comp (B.periodicGraphSubmodule g).subtypeL).prod
      ((g.fieldsOperator.comp (B.periodicGraphSubmodule g).subtypeL).prod
        (dirichletPeriodicGradient hS hd hb g)))

theorem dirichletHeatFields_apply {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
    (hb : Bornology.IsBounded S) (g : TimeGrid)
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) :
    dirichletHeatFields hS hd hb g p=
      (g.pathL2 p.path,p.derivative,p.operatorImage,dirichletPeriodicGradient hS hd hb g p) := rfl

/-- Extends each of the four Dirichlet heat fields by zero from the subdomain. -/
@[expose]
def subdomainHeatFields (S T : Set (SpatialCoordinates d)) (g : TimeGrid) :
    DirichletHeatFields T g →L[ℝ] DirichletHeatFields S g :=
  let e := (subdomainZeroExtendCLM (E := ℝ) S T).compLpL 2 g.timeMeasure
  let eG := (subdomainZeroExtendCLM (E := DerivativeFiber d 1) S T).compLpL 2 g.timeMeasure
  e.prodMap (e.prodMap (e.prodMap eG))

theorem subdomainHeatFields_apply (S T : Set (SpatialCoordinates d)) (g : TimeGrid)
    (p : DirichletHeatFields T g) :
    subdomainHeatFields S T g p=
      ((subdomainZeroExtendCLM S T).compLp p.1,
        (subdomainZeroExtendCLM S T).compLp p.2.1,
        (subdomainZeroExtendCLM S T).compLp p.2.2.1,
        (subdomainZeroExtendCLM S T).compLp p.2.2.2) := rfl

end Papers.arxiv_2610_02983
