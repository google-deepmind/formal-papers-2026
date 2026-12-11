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

public import Papers.arxiv_2610_02983.Spatial.FirstGradientAssembly

/-! Assemble the genuine H¹ jet of a scalar L² state from its proved weak
coordinate derivatives; the full gradient norm is exactly their square sum. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  {S : Set (SpatialCoordinates d)}

/-- Combines a scalar L² value and its coordinate derivatives into first-order jet fields. -/
@[expose]
def coordinateFirstFields (u : Lp ℝ 2 ν) (v : Fin d → Lp ℝ 2 ν) : JetFields d 1 ν :=
  Fin.cases ((OperatorMultiplier.const scalarZeroFiber).map u) (fun j => by
    have hj : j=0 := Fin.eq_zero j
    subst j
    exact firstGradientAssembly v)

/-- Builds a first-order Sobolev jet from a value and verified weak coordinate derivatives. -/
@[expose]
def coordinateFirstJet (u : Lp ℝ 2 ν) (v : Fin d → Lp ℝ 2 ν)
    (h : ∀ i, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ i) u (v i)) :
    WeakSobolevJet d 1 ν S := by
  refine ⟨coordinateFirstFields u v,?_⟩
  intro k α i
  have hk : k=0 := Fin.eq_zero k
  subst k
  have ha : α=Sym.nil := Sym.eq_nil_of_card_zero α
  subst α
  change IsWeakSpatialDerivative ν S _
    (derivativeComponent Sym.nil ((OperatorMultiplier.const scalarZeroFiber).map u))
    (derivativeComponent (Sym.cons i Sym.nil) (firstGradientAssembly v))
  rw [scalarZeroFiber_component,firstGradientAssembly_component]
  exact h i

theorem coordinateFirstJet_value [IsLocallyFiniteMeasure ν]
    (u : Lp ℝ 2 ν) (v : Fin d → Lp ℝ 2 ν)
    (h : ∀ i, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ i) u (v i)) :
    WeakSobolevJet.value (coordinateFirstJet u v h)=u := by
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure
  calc
    _ = derivativeComponent Sym.nil (WeakSobolevJet.field 0 (coordinateFirstJet u v h)) :=
      LinearMap.comp_apply _ _ _
    _ = u := scalarZeroFiber_component u Sym.nil

theorem coordinateFirstJet_gradient_norm_sq
    (u : Lp ℝ 2 ν) (v : Fin d → Lp ℝ 2 ν)
    (h : ∀ i, IsWeakSpatialDerivative ν S (EuclideanSpace.basisFun (Fin d) ℝ i) u (v i)) :
    ‖WeakSobolevJet.field 1 (coordinateFirstJet u v h)‖^2=∑ i : Fin d, ‖v i‖^2 := by
  change ‖firstGradientAssembly v‖^2= _
  rw [derivativeField_norm_sq,← Equiv.sum_comp Sym.oneEquiv
    (fun α => ‖derivativeComponent α (firstGradientAssembly v)‖^2)]
  simp only [show ∀ i : Fin d, Sym.oneEquiv i=Sym.cons i Sym.nil from fun _ => rfl,
    firstGradientAssembly_component]

end Papers.arxiv_2610_02983
