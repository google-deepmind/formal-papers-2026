/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PinchingEqualityCases

/-!
# Vanishing classical subentropy and point masses

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Representations Pinching
open scoped BigOperators ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Unit mass at the indicated label. -/
@[expose] def pointMass (i : X) : X → ℝ := fun j ↦ if j = i then 1 else 0

omit [Fintype X] in
/-- A label has probability one exactly when the distribution is concentrated at that label. -/
theorem eq_pointMass_iff_probability_one [Finite X] (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (i : X) :
    p = pointMass i ↔ p i = 1 := by
  let := Fintype.ofFinite X
  rw [mem_simplexWeights] at hp
  constructor
  · rintro rfl
    simp [pointMass]
  · intro hi
    have hsum := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
    rw [hp.2, hi] at hsum
    have hzero : ∑ j ∈ Finset.univ.erase i, p j = 0 := by linarith
    have hoff := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hp.1 j)).mp hzero
    funext j
    by_cases hji : j = i
    · subst j; simpa [pointMass] using hi
    · simpa [pointMass, hji] using hoff j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)

/-- Classical subentropy is nonnegative and vanishes exactly at the point masses. -/
theorem classical_zero (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X)) :
    0 ≤ classicalSubentropy p ∧ (classicalSubentropy p = 0 ↔ ∃ x, p = pointMass x) := by
  rw [mem_simplexWeights] at hp
  let v (k : X × Unit) : ℂ := (Real.sqrt (p k.1) : ℂ)
  have hsq (x : X) (b : Unit) : Complex.normSq (v (x,b)) = p x := by
    simp [v, Complex.normSq_ofReal, Real.mul_self_sqrt (hp.1 x)]
  have hm : (fun x ↦ ∑ b, Complex.normSq (v (x,b))) = p := by
    funext x
    simpa only [Fintype.sum_unique] using hsq x ()
  have hv : amplitude v v = 1 := by
    have h : ((∑ x, ∑ b, Complex.normSq (v (x,b)) : ℝ) : ℂ) = 1 := by
      simp only [hsq, Fintype.sum_unique, hp.2, Complex.ofReal_one]
    simpa only [amplitude, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self, starRingEnd_apply] using h
  obtain ⟨i, _⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hz
    have hs := hp.2
    simp [hz] at hs
  have hg : gain (projector v) = classicalSubentropy p :=
    (pure_block_pinching v hv).trans (congrArg classicalSubentropy hm)
  have ht : (projector v).trace = 1 := by
    simpa only [projector, Matrix.trace_vecMulVec, amplitude, dotProduct_comm] using hv
  rw [← hg]
  refine ⟨(actual_pinching_gap_laws (i,())).2 _ (Matrix.posSemidef_vecMulVec_self_star _) ht, ?_⟩
  rw [pure_gain_zero_iff_single_block v hv]
  constructor
  · rintro ⟨x, hx⟩
    have hoff (y : X) (hy : y ≠ x) : p y = 0 := by
      rw [← hsq y (), hx (y,()) hy, Complex.normSq_zero]
    have hone : p x = 1 := by
      have hs := hp.2
      rwa [Finset.sum_eq_single x (fun y _ hy ↦ hoff y hy) (by simp)] at hs
    exact ⟨x, funext fun y ↦ by by_cases hy : y = x <;> simp [pointMass, hy, hone, hoff]⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rintro ⟨y,b⟩ hy
    apply Complex.normSq_eq_zero.mp
    simp only [hsq, hx, pointMass, ite_eq_right hy]

end Papers.arxiv_2611_30220.Measurement
