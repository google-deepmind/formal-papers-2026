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

public import Papers.fourier_ten_percent.FourierFreeModelScalarResolvent
public import Papers.fourier_ten_percent.FourierWordProbability
public import Papers.fourier_ten_percent.FourierPencilComparison
import Mathlib.Tactic.NormNum

/-! Identify the endpoint reference of the finite word estimate with the
atomwise conditional expectation in the actual free model. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI

variable {B J I Ω : Type*} [DecidableEq B] [Monoid J] [Fintype J] [DecidableEq J]

/-- Bounded operators on the reduced-word Hilbert space for the factors indexed by `B`. -/
abbrev ModelAlgebra (B J : Type*) [Monoid J] := Operator (Word (fun _ : B => J))
/-- One finite color probability law for each factor. -/
abbrev ColorMass (B J : Type*) [Fintype J] := B → Mass J

/-- The indicator of the color in a label, centered by its marginal probability. -/
@[expose] def indicatorCentered (p : ColorMass B J) (a : B × J) (k : J) : ℝ :=
  (if k=a.2 then 1 else 0) - (p a.1).val a.2

/-- Replace each label in a word by the corresponding centered color function. -/
def centeredColorList (p : ColorMass B J) (w : List (B × J)) : List (Color (fun _ : B => J)) :=
  w.map (fun a => ⟨a.1,fun k => (indicatorCentered p a k : ℂ)⟩)

omit [DecidableEq B] in
private theorem function_mean_zero (p : ColorMass B J) (a : B × J) :
    colorMatrix (p a.1) (fun k => (indicatorCentered p a k:ℂ)) 1 1 = 0 := by
  rw [colorMatrix_mean]
  have h : ∑ k, (p a.1).val k * indicatorCentered p a k = 0 := by
    simp only [indicatorCentered,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,(p a.1).property.2]
    simp
  exact_mod_cast h

omit [DecidableEq B] in
theorem centeredColorList_reduced (p : ColorMass B J) (w : List (B × J))
    (hr : (w.map Prod.fst).IsChain (· ≠ ·)) :
    Reduced (colorLetters p (centeredColorList p w)) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨function_mean_zero p a,?_,ih (List.IsChain.tail hr)⟩
    cases w with
    | nil => simp
    | cons b w =>
      have hne : a.1 ≠ b.1 := (List.isChain_cons_cons.mp hr).1
      simp [hne.symm]

/-- The projection for the labeled color in the reduced free model. -/
@[expose] def freeAtoms (p : ColorMass B J) (a : B × J) : ModelAlgebra B J :=
    atomProjection p a.1 a.2

/-- The concrete free color projections satisfy exactly the relations needed
by the polynomial comparison. -/
theorem freeAtoms_orthogonal (p : ColorMass B J) (a b : B × J) (h : a.1 = b.1) :
    freeAtoms p a * freeAtoms p b = (if a=b then 1 else 0 : ℝ) • freeAtoms p a := by
  obtain ⟨u,k⟩ := a
  obtain ⟨v,l⟩ := b
  change u=v at h
  subst v
  by_cases hk : k=l
  · subst l; simp [freeAtoms,atomProjection_sq]
  · simp only [freeAtoms,atomProjection,← colorOperator_mul]
    have hkl : (Pi.single k (1:ℂ))*(Pi.single l (1:ℂ)) = (fun _ : J => (0:ℂ)) := by
      ext j
      by_cases hj : j=k <;> by_cases hl : j=l <;> simp_all
    rw [hkl,colorOperator_const]
    simp [hk]

theorem freeAtoms_centered (p : ColorMass B J) (a : B × J) :
    FourierCenteredWords.centered (fun a : B×J => (p a.1).val a.2) (freeAtoms p) a =
    colorOperator p a.1 (fun k => (indicatorCentered p a k:ℂ)) := by
  have e : (fun k => (indicatorCentered p a k:ℂ)) =
      Pi.single a.2 (1:ℂ) + fun _ : J => - ((p a.1).val a.2:ℂ) := by
    funext k
    by_cases hk : k=a.2 <;> simp [indicatorCentered,hk,sub_eq_add_neg]
  rw [e,colorOperator_add,colorOperator_const,neg_smul,op_ofReal_smul]
  rfl

theorem centeredWord_actual (p : ColorMass B J) (w : List (B × J)) :
    FourierPencilComparison.word
      (FourierCenteredWords.centered (fun a : B×J => (p a.1).val a.2) (freeAtoms p)) w =
      colorWord p (centeredColorList p w) := by
  simp [FourierPencilComparison.word,colorWord,centeredColorList,List.map_map,Function.comp_def,
    funext (freeAtoms_centered p)]

/-- Linear observation functional on the reduced free algebra. Off-diagonal
observations and observations between different bases have zero reference. -/
@[expose] def freeObservation [DecidableEq I] (p : ColorMass B J) (s t : B) (i j : I) (k : J) :
    ModelAlgebra B J →ₗ[ℝ] ℂ :=
  if s=t ∧ i=j then (conditionalValue p s k).toLinearMap.restrictScalars ℝ else 0

/-- On every reduced centered word the finite path reference is exactly the
corresponding linear observation of the actual free operators. -/
theorem referenceEntry_free [DecidableEq I] (p : ColorMass B J)
    (color : B → I → Ω → J) (σ : I → Ω) (s t : B) (w : List (B × J))
    (hr : (w.map Prod.fst).IsChain (· ≠ ·)) (i j : I) (hk : 0 < (p s).val (color s i (σ i))) :
    FourierWordProbability.referenceEntry s t
      (fun a u z => indicatorCentered p a (color a.1 u z)) σ w i j =
    freeObservation p s t i j (color s i (σ i))
      (FourierPencilComparison.word
        (FourierCenteredWords.centered (fun a : B×J => (p a.1).val a.2) (freeAtoms p)) w) := by
  classical
  rw [centeredWord_actual]
  by_cases h : s=t ∧ i=j
  · obtain ⟨rfl,rfl⟩ := h
    simp only [freeObservation,
      FourierWordProbability.referenceEntry]
    cases w with
    | nil =>
      change 1 = conditionalValue p s _ 1
      rw [← colorOperator_one p s,conditionalValue_color _ _ _ hk]
      rfl
    | cons a w =>
      cases w with
      | nil =>
        by_cases ha : a.1=s
        · obtain ⟨u,k⟩ := a; change u=s at ha; subst u
          simp [centeredColorList,colorWord,conditionalValue_color p s _ hk]
        · have z :=
              conditionalValue_reduced p s (color s i (σ i)) _ (centeredColorList_reduced p [a] hr)
            (by exact ⟨a.1,by simp [centeredColorList],ha⟩)
          simpa [ha] using z.symm
      | cons b w =>
        have hne : a.1 ≠ b.1 := (List.isChain_cons_cons.mp hr).1
        symm
        apply conditionalValue_reduced _ _ _ _ (centeredColorList_reduced _ _ hr)
        by_cases ha : a.1=s
        · exact ⟨b.1,by simp [centeredColorList],ha ▸ hne.symm⟩
        · exact ⟨a.1,by simp [centeredColorList],ha⟩
  · simp [freeObservation,FourierWordProbability.referenceEntry,h]

end FourierFreeModel

end

end Papers.fourier_ten_percent
