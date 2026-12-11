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

public import Papers.arxiv_2610_02983.Section3.OriginalForm

/-! Construct the Hilbert bounded form from the original bilinear form and
its explicit H^m norm bound. Thus the continuous-map representation adds no
analytic assumption to A1. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

/-- A real bilinear form bundled as a continuous bilinear map using its given product-norm
bound. -/
@[expose]
def boundedRealForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℝ) (hf : ∀ u v, ‖f u v‖ ≤ C * ‖u‖ * ‖v‖) :
    E →L[ℝ] E →L[ℝ] ℝ := f.mkContinuous₂ C hf

variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
  (V : Submodule ℝ (Lp ℝ 2 ν))

/-- The linear map sending a conforming Sobolev state to its L² value as an element of V. -/
@[expose]
def conformingValue : conformingHilbert (m := m) (S := S) V →ₗ[ℝ] V :=
  (conformingEmbed (m := m) (S := S) V).toLinearMap.codRestrict V (fun u => u.property)

namespace OriginalForm
variable (hV : V ≤ sobolevSubspace d m ν S)
  (hclosed : IsClosed {u : WeakSobolevJet d m ν S | WeakSobolevJet.value u ∈ V})
  (hdense : Dense (V : Set (Lp ℝ 2 ν))) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (C : ℝ) (hbound : ∀ u v : conformingHilbert (m := m) (S := S) V,
    |a (conformingValue (m := m) (S := S) V u) (conformingValue (m := m)
      (S := S) V v)| ≤ C * ‖u‖ * ‖v‖)
  (hsym : ∀ u v, a u v = a v u)
  (hcoer : ∃ c > (0 : ℝ), ∀ u : conformingHilbert (m := m) (S := S) V,
    c * ‖u‖ * ‖u‖ ≤ a (conformingValue (m := m) (S := S) V u) (conformingValue (m := m)
      (S := S) V u))

/-- The original form induced by a symmetric bilinear form on V that is bounded and coercive in
the conforming Sobolev norm. -/
@[expose]
def ofBilinear : OriginalForm (m := m) hS hν where
  V := V
  sobolev := hV
  closed := hclosed
  dense := hdense
  form := by
    letI : NormedSpace ℝ (conformingHilbert (m := m) (S := S) V) := inferInstance
    let f : conformingHilbert (m := m) (S := S) V →ₗ[ℝ]
        conformingHilbert (m := m) (S := S) V →ₗ[ℝ] ℝ :=
      a.compl₁₂ (conformingValue (m := m) (S := S) V) (conformingValue (m := m) (S := S) V)
    exact @boundedRealForm (conformingHilbert (m := m) (S :=
      S) V) inferInstance inferInstance f C (fun u v => by
      change ‖a (conformingValue (m := m) (S := S) V u) (conformingValue (m := m) (S :=
        S) V v)‖ ≤ C*‖u‖*‖v‖
      rw [Real.norm_eq_abs]
      exact hbound u v)
  symmetric u v := hsym _ _
  coercive := hcoer

/-- The realized scalar form agrees on all original V states. -/
theorem ofBilinear_scalarForm (u v : V) :
    (ofBilinear hS hν V hV hclosed hdense a C hbound hsym hcoer).scalarForm u v = a u v := by
  let B := ofBilinear hS hν V hV hclosed hdense a C hbound hsym hcoer
  change B.form (B.valueEquiv.symm u) (B.valueEquiv.symm v) = a u v
  change a (B.valueEquiv (B.valueEquiv.symm u)) (B.valueEquiv (B.valueEquiv.symm v)) = a u v
  exact congrArg₂ (fun x y : B.V => a x y) (B.valueEquiv.apply_symm_apply u)
    (B.valueEquiv.apply_symm_apply v)
end OriginalForm
end Papers.arxiv_2610_02983
