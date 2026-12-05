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

public import Papers.fourier_ten_percent.FourierFreeModelMass
public import Mathlib.Algebra.Star.Subalgebra

/-! Centered alternating products span the concrete algebraic color algebra.
These lemmas allow a linear identity for reduced products to be used for an
arbitrary product of finite color functions. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix Monoid.CoprodI

private theorem colorMatrix_sub_const {I : Type*} [Fintype I] [DecidableEq I] [One I]
    (p : Mass I) (f : I → ℂ) (c : ℂ) :
    colorMatrix p (fun i => f i - c) = colorMatrix p f - c • 1 := by
  have hd : diagonal (fun i => f i-c) = diagonal f - c • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp [colorMatrix,hd,Matrix.mul_sub,Matrix.sub_mul,
    colorRotation_sq]

private theorem block_sub_const {I T W : Type*} [Fintype I] [DecidableEq I]
    (e : W ≃ I × T) (A : Matrix I I ℂ) (c : ℂ) :
    block e (A - c • 1) = block e A - c • 1 := by
  conv_rhs => rw [← block_one e]
  simp [block,sub_smul,smul_smul,Finset.sum_sub_distrib,Finset.smul_sum]

variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

/-- A factor index paired with a complex-valued function on its colors. -/
abbrev Color (G : S → Type*) := Σ s, G s → ℂ

/-- Represent the color functions in a word by their marginal matrices. -/
@[expose] def colorLetters (p : ∀ s, Mass (G s)) (w : List (Color G)) : List (Letter G) :=
  w.map fun a => ⟨a.1,colorMatrix (p a.1) a.2⟩

theorem wordOperator_colorLetters (p : ∀ s, Mass (G s)) (w : List (Color G)) :
    wordOperator (colorLetters p w) = colorWord p w := by
  simp [wordOperator, colorWord, colorLetters, colorOperator, List.map_map, Function.comp_def]

/-- The operators represented by reduced words of color functions. -/
@[expose] def reducedSet (p : ∀ s, Mass (G s)) : Set (Operator (Word G)) :=
  {x | ∃ w, Reduced (colorLetters p w) ∧ colorWord p w = x}

private theorem mem_span_reduced (p : ∀ s, Mass (G s)) (w : List (Color G))
    (h : Reduced (colorLetters p w)) : colorWord p w ∈ Submodule.span ℂ (reducedSet p) :=
  Submodule.subset_span ⟨w,h,rfl⟩

private theorem prepend_distinct (p : ∀ s, Mass (G s)) (s : S) (f : G s → ℂ)
    (w : List (Color G)) (hw : Reduced (colorLetters p w))
    (diff : ∀ r, w.map Sigma.fst ≠ s :: r) :
    colorOperator p s f * colorWord p w ∈ Submodule.span ℂ (reducedSet p) := by
  let c := colorMatrix (p s) f 1 1
  let g := fun i => f i - c
  have hzero : colorMatrix (p s) g 1 1 = 0 := by
    rw [colorMatrix_sub_const]
    simp [c]
  have hg : Reduced (colorLetters p (⟨s,g⟩ :: w)) := by
    refine ⟨hzero,?_,hw⟩
    simpa [colorLetters, List.map_map, Function.comp_def] using diff
  have he : colorOperator p s g = colorOperator p s f - c • 1 := by
    unfold colorOperator
    rw [colorMatrix_sub_const,block_sub_const]
  have hc := (Submodule.span ℂ (reducedSet p)).add_mem
    (mem_span_reduced p _ hg)
    ((Submodule.span ℂ (reducedSet p)).smul_mem c (mem_span_reduced p w hw))
  change colorOperator p s g * colorWord p w + c • colorWord p w ∈ _ at hc
  simpa [he,sub_mul,smul_mul_assoc] using hc

private theorem prepend_reduced (p : ∀ s, Mass (G s)) (s : S) (f : G s → ℂ)
    (w : List (Color G)) (hw : Reduced (colorLetters p w)) :
    colorOperator p s f * colorWord p w ∈ Submodule.span ℂ (reducedSet p) := by
  cases w with
  | nil => exact prepend_distinct p s f [] hw (by simp)
  | cons a r =>
    obtain ⟨j,g⟩ := a
    by_cases hj : j = s
    · subst j
      change colorOperator p s f * (colorOperator p s g * colorWord p r) ∈ _
      rw [← mul_assoc, ← colorOperator_mul]
      apply prepend_distinct _ _ _ _ hw.2.2
      simpa [colorLetters, List.map_map, Function.comp_def] using hw.2.1
    · exact prepend_distinct p s f _ hw (by simp [hj])

theorem colorWord_mem_reduced_span (p : ∀ s, Mass (G s)) (w : List (Color G)) :
    colorWord p w ∈ Submodule.span ℂ (reducedSet p) := by
  induction w with
  | nil => exact mem_span_reduced p [] trivial
  | cons a r ih =>
    change colorOperator p a.1 a.2 * colorWord p r ∈ _
    generalize hz : colorWord p r = z at ih ⊢
    clear hz
    induction ih using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,hw,rfl⟩ := hx
      exact prepend_reduced p a.1 a.2 w hw
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
    | smul c x _ hx => simpa [mul_smul_comm] using Submodule.smul_mem _ c hx

theorem colorWord_append (p : ∀ s, Mass (G s)) (v w : List (Color G)) :
    colorWord p (v ++ w) = colorWord p v * colorWord p w := by
  simp [colorWord]

/-- The set of all one-factor color operators. -/
@[expose] def colorGenerators (p : ∀ s, Mass (G s)) : Set (Operator (Word G)) :=
  Set.range fun a : Color G => colorOperator p a.1 a.2

/-- The concrete algebraic color algebra is spanned by reduced products. -/
theorem adjoin_le_reduced_span (p : ∀ s, Mass (G s)) :
    (Algebra.adjoin ℂ (colorGenerators p)).toSubmodule ≤ Submodule.span ℂ (reducedSet p) := by
  rw [Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro x hx
  have h : ∃ w, colorWord p w = x := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact ⟨[a],by simp [colorWord]⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v,rfl⟩ := hx
      obtain ⟨w,rfl⟩ := hy
      exact ⟨v++w,colorWord_append _ _ _⟩
  obtain ⟨w,rfl⟩ := h
  exact colorWord_mem_reduced_span _ _

end FourierFreeModel

end

end Papers.fourier_ten_percent
