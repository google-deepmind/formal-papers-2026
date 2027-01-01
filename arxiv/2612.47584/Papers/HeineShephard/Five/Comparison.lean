/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.FaceVolume

/-!
# Comparing volume with the test polytopes of a fan

A single family of vectors must work for all weights and all tests.
The normal defining the test face is fixed by the cone, even when the
atom at which the support functions are evaluated is on the boundary.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

/-- The slots in Lemma 5.1. For a cone of dimension j we allow n + j vectors
for each exponent of total degree j − 1. Unused slots contain the zero vector. -/
abbrev Atoms (Q : Fan d) (n : ℕ) :=
  ∀ F : Q.Face, MultiIndex n (F.j - 1) → Fin (n + F.j) → Normal d

/-- Each support vector belongs to its prescribed closed normal cone. -/
def InCones (Q : Fan d) (A : Atoms Q n) : Prop :=
  ∀ F α i, A F α i ∈ F.cone

/-- The monomial indexed by a multi-index, with no multinomial factor. -/
def weight {r : ℕ} (x : Fin n → ℝ) (α : MultiIndex n r) : ℝ :=
  ∏ i, x i ^ (α.val i : ℕ)

/-- Difference of support values at one of the chosen normals. -/
def supportGap (Y P : Body d) (u : Normal d) : ℝ :=
  BodySupport.support Y u - BodySupport.support P u

/-- The right hand side of (5.1) and (5.4). -/
def comparisonSum (Q : Fan d) (K : Fin n → Body d) (A : Atoms Q n)
    (x : Fin n → ℝ) (P : Body d) : ℝ :=
  ∑ F : Q.Face, ∑ α : MultiIndex n (F.j - 1),
    weight x α * F.faceVolume P * ∑ i, supportGap (weightedSum K x) P (A F α i)

/-- Equation (5.4) for a prescribed coefficient vector. No realizability
assumption is made on the left hand side. -/
def HasComparison (Q : Fan d) (K : Fin n → Body d) (c : Coefficients n d) : Prop :=
  ∃ A : Atoms Q n, InCones Q A ∧
    ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
      evaluate c x - bodyVolume P = comparisonSum Q K A x P

/-- If the sum itself is an admissible test, all the support differences vanish. -/
theorem HasComparison.eq_at_test {K : Fin n → Body d} {c : Coefficients n d}
    (h : HasComparison Q K c) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (ht : Q.IsTest (weightedSum K x)) : evaluate c x = volumeFunction K x := by
  obtain ⟨A, _, hA⟩ := h
  have he := hA x hx _ ht
  simp only [comparisonSum, supportGap, sub_self, Finset.sum_const_zero, mul_zero] at he
  exact sub_eq_zero.mp he

/-- First observation of §5.2, applied simultaneously to all weights. -/
theorem HasComparison.realizes_of_test {K : Fin n → Body d} {c : Coefficients n d}
    (h : HasComparison Q K c)
    (ht : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → Q.IsTest (weightedSum K x)) :
    Realizes K c := fun x hx => h.eq_at_test hx (ht x hx)

end Papers.HeineShephard.Comparison

end
