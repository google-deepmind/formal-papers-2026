/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ZeroPinching

/-!
# Corollary 7: zero conditional subentropy

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Representations Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

theorem conditional_zero_of_perfect (i : X) (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (ht : (∑ x, A x).trace = 1) (h : guessingProbability A = 1) : conditionalQ A = 0 := by
  classical
  obtain ⟨M, hM, he⟩ := (perfect_iff_attained i A hA ht).mp h
  have hsum : ∑ x, (M x * A x).trace.re = ∑ x, outcome A (M x) :=
    he.trans (sum_outcomes A ht M hM).symm
  have hd := (Finset.sum_eq_sum_iff_of_le
    (fun x _ ↦ diagonal_le_outcome A hA _ (hM.1 x) x)).mp hsum
  have havg : posteriorAverage A M = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hq := (Finset.mem_filter.mp hx).2
    have hp : posterior A (M x) ∈ Set.range (simplexCoordinates X) := by
      rw [← posterior_effect A hA]
      apply mem_simplexWeights.mpr
      exact labelPosterior_probability _ ((hM.1 x).conjTranspose_mul_mul_same _)
        ((mass_effect A hA _).symm ▸ hq)
    have hpost : posterior A (M x) x = 1 := by
      rw [posterior, hd x (Finset.mem_univ _), div_self hq.ne']
    rw [(classical_zero _ hp).2.mpr ⟨x, (eq_pointMass_iff_probability_one _ hp x).2 hpost⟩,
      mul_zero]
  have hb := (measurement_comparison A hA ht M hM).1
  exact le_antisymm (hb.2.trans_eq havg) hb.1

/-- Corollary 7. Zero conditional subentropy, optimal guessing probability one, and orthogonality
of the supports of all distinct positive-prior signals are equivalent. -/
theorem corollary_seven (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) :
    let A := fun x ↦ p x • ρ x
    (conditionalQ A = 0 ↔ guessingProbability A = 1) ∧
      (guessingProbability A = 1 ↔ orthogonalSupports p ρ) ∧
      (conditionalQ A = 0 ↔ orthogonalSupports p ρ) := by
  let A x := p x • ρ x
  obtain ⟨hp_nonneg, hp_sum⟩ := mem_simplexWeights.mp hp
  have hA x : (A x).PosSemidef := (hρ x).1.smul (hp_nonneg x)
  have ht : (∑ x, A x).trace = 1 := by
    simp only [A, Matrix.trace_sum, Matrix.trace_smul, fun x ↦ (hρ x).2, Complex.real_smul,
      mul_one, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
  have hX : Nonempty X := by
    by_contra! he
    have : IsEmpty X := he
    simp at hp_sum
  let i := Classical.choice hX
  have a := orthogonal_of_zero p hp ρ hρ
  have b (ho : orthogonalSupports p ρ) : guessingProbability A = 1 := by
    obtain ⟨M, hM, hsum, hs⟩ :=
      perfect_projective_measurement_of_orthogonal_supports p hp_nonneg hp_sum ρ
        (fun x ↦ (hρ x).2) ho
    exact (perfect_iff_attained i A hA ht).2 ⟨M, ⟨fun x ↦ (hM x).nonneg.posSemidef, hsum⟩, hs⟩
  have c := conditional_zero_of_perfect i A hA ht
  exact ⟨⟨b ∘ a, c⟩, ⟨a ∘ c, b⟩, ⟨a, c ∘ b⟩⟩

end Papers.arxiv_2611_30220.Measurement
