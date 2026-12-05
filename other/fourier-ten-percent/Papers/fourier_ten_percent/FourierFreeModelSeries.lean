/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelAlternating
public import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.Abel

/-! Evaluation of the alternating resolvent series on the vacuum and each
positive-mass color, and the inverse identity obtained from its two recursions. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {I : Type*} [Monoid I] [Fintype I] [DecidableEq I]

/-- The two alternating word series combined with a single copy of the vacuum. -/
def fullSeries (p : Mass I) (f : I → ℂ) : Hilbert (BinaryWord I) :=
  alternatingSum p f false + alternatingSum p f true - vacuum

/-- The two initial-factor recursions combine into an inverse equation. -/
theorem series_equation (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (var : colorMatrix p (star f * f) 1 1 = (q : ℂ) ^ 2)
    (K : Bool → Operator (BinaryWord I)) (m : ℂ)
    (localInv : ∀ s, K s * (1 + colorOperator (repeatedMass p) s f) = m • 1) :
    (K false + K true - m • 1) (fullSeries p f) = m • vacuum := by
  have hfactor (s : Bool) :
      (1 + colorOperator (repeatedMass p) s f) (alternatingSum p f (!s)) = fullSeries p f := by
    have h := alternatingSum_eq p f hc q hq hq' var s
    cases s <;> simp only [Bool.not_false,Bool.not_true] at * <;>
      simp only [add_apply,_root_.one_apply_eq_self,fullSeries] <;> rw [h] <;> abel
  have hK (s : Bool) : K s (fullSeries p f) = m • alternatingSum p f (!s) := by
    rw [← hfactor s,← _root_.mul_apply_eq_comp,localInv]
    rfl
  simp only [sub_apply,add_apply,hK,smul_apply, _root_.one_apply_eq_self,
    Bool.not_false, Bool.not_true]
  rw [fullSeries,smul_sub,smul_add]
  abel

/-- The normalized coefficient of a vacuum vector at the specified color. -/
def colorCoefficient (p : Mass I) (s : Bool) (j : I) : Hilbert (BinaryWord I) →L[ℂ] ℂ :=
  (p.val j : ℂ)⁻¹ • innerSL ℂ (atomProjection (repeatedMass p) s j vacuum)

theorem colorCoefficient_eq (p : Mass I) (s : Bool) (j : I) (X : Operator (BinaryWord I))
    (hx : X ∈ reducedAlgebra (repeatedMass p)) :
    colorCoefficient p s j (X vacuum) = conditionalValue (repeatedMass p) s j X := by
  rw [conditionalValue_as_trace _ _ _ _ hx,← vectorFunctional_mean]
  change (p.val j : ℂ)⁻¹ * ⟪atomProjection _ s j vacuum,X vacuum⟫_ℂ =
    ⟪vacuum,atomProjection (repeatedMass p) s j (X vacuum)⟫_ℂ / (p.val j : ℂ)
  have h := (atomProjection (repeatedMass p) s j).adjoint_inner_right vacuum (X vacuum)
  rw [← star_eq_adjoint,atomProjection_star] at h
  rw [h,div_eq_inv_mul]

theorem colorCoefficient_vacuum (p : Mass I) (s : Bool) (j : I) (hj : 0 < p.val j) :
    colorCoefficient p s j vacuum = 1 := by
  have h := colorCoefficient_eq p s j (colorOperator (repeatedMass p) s 1)
    (colorOperator_mem _ _ _)
  rw [conditionalValue_color _ _ _ hj,colorOperator_one,_root_.one_apply_eq_self] at h
  exact h

private theorem colorWord_mem (p : Mass I) (w : List (Color (Family I))) :
    colorWord (repeatedMass p) w ∈ reducedAlgebra (repeatedMass p) := by
  apply (reducedAlgebra (repeatedMass p)).list_prod_mem
  rintro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact colorOperator_mem _ _ _

theorem colorCoefficient_two_more (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (s t : Bool) (j : I) (n : ℕ) :
    colorCoefficient p s j (alternatingVector p f t (n+2)) = 0 := by
  rw [alternatingVector,colorCoefficient_eq _ _ _ _ (colorWord_mem _ _)]
  apply conditionalValue_reduced _ _ _ _ (alternating_reduced p f hc _ _)
  cases s <;> cases t <;> simp [alternatingColors]

theorem colorCoefficient_one (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (s t : Bool) (j : I) (hj : 0 < p.val j) :
    colorCoefficient p s j (alternatingVector p f t 1) = if s=t then f j else 0 := by
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl,alternatingVector_succ,alternatingVector_zero,colorCoefficient_eq _ _ _ _
      (colorOperator_mem _ _ _),conditionalValue_color _ _ _ hj]
  · rw [ite_eq_right h,alternatingVector,colorCoefficient_eq _ _ _ _ (colorWord_mem _ _)]
    apply conditionalValue_reduced _ _ _ _ (alternating_reduced p f hc _ _)
    exact ⟨t,by simp [alternatingColors],Ne.symm h⟩

theorem colorCoefficient_sum (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (var : colorMatrix p (star f * f) 1 1 = (q : ℂ) ^ 2)
    (s t : Bool) (j : I) (hj : 0 < p.val j) :
    colorCoefficient p s j (alternatingSum p f t) = 1 + if s=t then f j else 0 := by
  let L := colorCoefficient p s j
  let d := if s=t then f j else 0
  have hs := (L.hasSum (alternating_summable p f hc q hq hq' var t).hasSum)
  have hd := (hasSum_ite_eq (0:ℕ) (1:ℂ)).add (hasSum_ite_eq 1 d)
  apply hs.unique
  apply hd.congr_fun
  intro n
  cases n with
  | zero => simpa [L] using (colorCoefficient_vacuum p s j hj)
  | succ n =>
    cases n with
    | zero => simpa [L,d] using (colorCoefficient_one p f hc s t j hj)
    | succ n => simpa [L] using (colorCoefficient_two_more p f hc s t j n)

theorem colorCoefficient_full (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (var : colorMatrix p (star f * f) 1 1 = (q : ℂ) ^ 2)
    (s : Bool) (j : I) (hj : 0 < p.val j) :
    colorCoefficient p s j (fullSeries p f) = 1 + f j := by
  simp only [fullSeries,map_sub,map_add,colorCoefficient_sum p f hc q hq hq' var s _ j hj,
    colorCoefficient_vacuum p s j hj]
  cases s <;> simp

end FourierFreeModel

end

end Papers.fourier_ten_percent
