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

public import Papers.arxiv_2610_02983.Spatial.SobolevTopology
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual weak Sobolev fields with the Hilbert norm given by the sum
of their L² squares. This is the energy topology, not the scalar H norm. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable (d m : ℕ) (ν : Measure (SpatialCoordinates d)) [IsFiniteMeasureOnCompacts ν]
  (S : Set (SpatialCoordinates d))

/-- The finite ℓ² product of the L² derivative-field spaces for orders zero through `m`. -/
abbrev HilbertJetFields := PiLp 2 (fun k : Fin (m+1) => Lp (DerivativeFiber d k.val) 2 ν)

/-- The weak jet constraints pulled back to the Hilbert product of derivative fields. -/
@[expose]
def hilbertJetSubmodule : Submodule ℝ (HilbertJetFields d m ν) :=
  (weakJetSubmodule d m ν S).comap (WithLp.linearEquiv 2 ℝ (JetFields d m ν)).toLinearMap

/-- The subspace of the Hilbert product of derivative fields satisfying the weak Sobolev jet
relations. -/
abbrev SobolevHilbert := hilbertJetSubmodule d m ν S

theorem hilbertJetSubmodule_isClosed :
    IsClosed (hilbertJetSubmodule d m ν S : Set (HilbertJetFields d m ν)) :=
  (weakJetSubmodule_isClosed d m ν S).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun k : Fin (m+1) => Lp
        (DerivativeFiber d k.val) 2 ν)).continuous

instance sobolevHilbert_completeSpace : CompleteSpace (SobolevHilbert d m ν S) := by
  let : IsClosed (hilbertJetSubmodule d m ν S : Set (HilbertJetFields d m ν)) :=
    hilbertJetSubmodule_isClosed d m ν S
  exact IsClosed.completeSpace_coe

variable {d m ν S}

/-- The continuous linear map viewing a Hilbert product Sobolev jet as a weak Sobolev jet. -/
@[expose]
def SobolevHilbert.toJet : SobolevHilbert d m ν S →L[ℝ] WeakSobolevJet d m ν S :=
  (((PiLp.continuousLinearEquiv 2 ℝ
    (fun k : Fin (m+1) => Lp (DerivativeFiber d k.val) 2 ν)).toContinuousLinearMap).comp
      (hilbertJetSubmodule d m ν S).subtypeL).codRestrict (weakJetSubmodule d m ν S)
        (fun u => u.property)

/-- The continuous linear map viewing a weak Sobolev jet as an element of the Hilbert product
realization. -/
@[expose]
def SobolevHilbert.ofJet : WeakSobolevJet d m ν S →L[ℝ] SobolevHilbert d m ν S :=
  (((PiLp.continuousLinearEquiv 2 ℝ
    (fun k : Fin (m+1) => Lp (DerivativeFiber d k.val) 2 ν)).symm.toContinuousLinearMap).comp
      (weakJetSubmodule d m ν S).subtypeL).codRestrict (hilbertJetSubmodule d m ν S)
        (fun u => u.property)

/-- The continuous linear equivalence between the Hilbert product realization and the weak
Sobolev jet space. -/
@[expose]
def SobolevHilbert.jetEquiv : SobolevHilbert d m ν S ≃L[ℝ] WeakSobolevJet d m ν S where
  toLinearEquiv :=
    { toLinearMap := SobolevHilbert.toJet.toLinearMap
      invFun := SobolevHilbert.ofJet
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  continuous_toFun := SobolevHilbert.toJet.continuous
  continuous_invFun := SobolevHilbert.ofJet.continuous

theorem SobolevHilbert.norm_sq (u : SobolevHilbert d m ν S) :
    ‖u‖^2 = ∑ k : Fin (m+1), ‖WeakSobolevJet.field k (SobolevHilbert.toJet u)‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ u.val

/-- The continuous linear map extracting the order-zero L² value of a Sobolev Hilbert jet. -/
@[expose]
def SobolevHilbert.value : SobolevHilbert d m ν S →L[ℝ] Lp ℝ 2 ν :=
  WeakSobolevJet.valueCLM.comp SobolevHilbert.toJet

variable [IsLocallyFiniteMeasure ν] (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)

include hS hν in
theorem SobolevHilbert.value_injective : Function.Injective (SobolevHilbert.value (d := d) (m :=
    m) (ν := ν) (S := S)) :=
  (WeakSobolevJet.value_injective hS hν).comp SobolevHilbert.jetEquiv.injective

end Papers.arxiv_2610_02983
