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
public import Papers.arxiv_2610_02983.Spatial.SobolevTopology

/-! A bounded smooth coefficient acts continuously on genuine H¹ jets,
with a proved weak product rule for every coordinate. -/
public noncomputable section

open MeasureTheory Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  {S : Set (SpatialCoordinates d)}

/-- The value and gradient fields produced by the first-order Leibniz rule. -/
@[expose]
def firstProductFields (w : BoundedMultiplier ν) (dw : Fin d → BoundedMultiplier ν)
    (u : WeakSobolevJet d 1 ν S) : JetFields d 1 ν :=
  Fin.cases ((OperatorMultiplier.const scalarZeroFiber).map (w.map (WeakSobolevJet.value u)))
    (fun j => by
      have hj : j=0 := Fin.eq_zero j
      subst j
      exact w.map (E :=
        DerivativeFiber d 1)
          (WeakSobolevJet.field (1 : Fin 2) u)+firstGradientAssembly (fun i => (dw i).map
              (WeakSobolevJet.value u)))

/-- The first-order Sobolev jet of a smooth bounded multiplier times a weak jet. -/
@[expose]
def weakFirstProduct (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (w : BoundedMultiplier ν) (dw : Fin d → BoundedMultiplier ν)
    (hw : ContDiffOn ℝ ∞ w.value S)
    (hdw : ∀ i, (dw i).value =ᵐ[ν]
      (fun x => fderiv ℝ w.value x (EuclideanSpace.basisFun (Fin d) ℝ i)))
    (u : WeakSobolevJet d 1 ν S) : WeakSobolevJet d 1 ν S := by
  refine ⟨firstProductFields w dw u,?_⟩
  intro k α i
  have hk : k=0 := Fin.eq_zero k
  subst k
  have ha : α=Sym.nil := Sym.eq_nil_of_card_zero α
  subst α
  change IsWeakSpatialDerivative ν S _
    (derivativeComponent Sym.nil ((OperatorMultiplier.const scalarZeroFiber).map (w.map
        (WeakSobolevJet.value u))))
    (derivativeComponent (Sym.cons i Sym.nil)
      (w.map (E := DerivativeFiber d 1)
        (WeakSobolevJet.field (1 : Fin 2) u)+firstGradientAssembly (fun j => (dw j).map
            (WeakSobolevJet.value u))))
  rw [scalarZeroFiber_component,map_add,derivativeComponent_multiplier,
      firstGradientAssembly_component]
  exact (WeakSobolevJet.field_weak_derivative u 0 Sym.nil i).mul hS hν w (dw i) hw (hdw i)

theorem weakFirstProduct_value (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (w : BoundedMultiplier ν) (dw : Fin d → BoundedMultiplier ν)
    (hw : ContDiffOn ℝ ∞ w.value S)
    (hdw : ∀ i, (dw i).value =ᵐ[ν]
      (fun x => fderiv ℝ w.value x (EuclideanSpace.basisFun (Fin d) ℝ i)))
    (u : WeakSobolevJet d 1 ν S) :
    WeakSobolevJet.value (weakFirstProduct hS hν w dw hw hdw u)=w.map (WeakSobolevJet.value u) :=
  scalarZeroFiber_component _ Sym.nil

variable [IsLocallyFiniteMeasure ν]

/-- Multiplication on first-order weak jets as a continuous linear operator. -/
@[expose]
def weakFirstProductCLM (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (w : BoundedMultiplier ν) (dw : Fin d → BoundedMultiplier ν)
    (hw : ContDiffOn ℝ ∞ w.value S)
    (hdw : ∀ i, (dw i).value =ᵐ[ν]
      (fun x => fderiv ℝ w.value x (EuclideanSpace.basisFun (Fin d) ℝ i))) :
    WeakSobolevJet d 1 ν S →L[ℝ] WeakSobolevJet d 1 ν S where
  toFun := weakFirstProduct hS hν w dw hw hdw
  map_add' u v := by
    apply WeakSobolevJet.value_injective hS hν
    simp only [weakFirstProduct_value,map_add,BoundedMultiplier.map_add]
  map_smul' a u := by
    apply WeakSobolevJet.value_injective hS hν
    simp only [weakFirstProduct_value,map_smul,BoundedMultiplier.map_smul,RingHom.id_apply]
  cont := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro k
    fin_cases k
    · exact (OperatorMultiplier.const scalarZeroFiber).continuousLinearMap.continuous.comp
        (w.continuousLinearMap.continuous.comp WeakSobolevJet.valueCLM.continuous)
    · change Continuous (fun u : WeakSobolevJet d 1 ν S =>
        w.map (E := DerivativeFiber d 1) (WeakSobolevJet.field (1 : Fin 2) u)+
          firstGradientAssembly (fun i => (dw i).map (WeakSobolevJet.value u)))
      exact (w.continuousLinearMap.continuous.comp (WeakSobolevJet.fieldCLM
          (1 : Fin 2)).continuous).add
        (firstGradientAssembly.continuous.comp (continuous_pi (fun i =>
          (dw i).continuousLinearMap.continuous.comp WeakSobolevJet.valueCLM.continuous)))

end Papers.arxiv_2610_02983
