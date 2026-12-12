/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalErrorCurve
public import Papers.arxiv_2611_30220.GuessingAttainment

/-!
# Lemma 8: the classical error bound for measurement posteriors

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ClassicalCurve

open Matrix MeasureTheory Set Representations Measurement
open scoped BigOperators ComplexOrder MatrixOrder

/-- The error of guessing a most probable label. On a finite nonempty type the supremum
is a maximum, including when several labels are tied. -/
@[expose] def mapError {X : Type*} (b : X → ℝ) : ℝ := 1 - sSup (range b)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

theorem classical_error_bound (m : ℕ) (hn : Fintype.card X = m + 2) (b : X → ℝ)
    (hb : b ∈ Set.range (simplexCoordinates X)) :
    classicalSubentropy b ≤ phi m (mapError b) ∧ mapError b ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hbNonneg, hbSum⟩ := mem_simplexWeights.mp hb
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hmax : IsGreatest (range b) (b i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi j (Finset.mem_univ j)
  rw [mapError, hmax.csSup_eq]
  refine ⟨classical_coordinate_bound_finite m hn b hb i, sub_nonneg.mpr ?_, ?_⟩
  · rw [← hbSum]
    exact Finset.single_le_sum (fun j _ ↦ hbNonneg j) (Finset.mem_univ i)
  · linarith [hbNonneg i]

open scoped Classical in
/-- Jensen's inequality for the posteriors of positive-probability outcomes. -/
theorem posterior_error_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    (q : Y → ℝ) (hq : q ∈ Set.range (simplexCoordinates Y)) (b : Y → X → ℝ)
    (hb : ∀ y, 0 < q y → b y ∈ Set.range (simplexCoordinates X)) :
    (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), q y * classicalSubentropy (b y)) ≤
      phi m (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), q y * mapError (b y)) := by
  rw [mem_simplexWeights] at hq
  let S := Finset.univ.filter (fun y ↦ 0 < q y)
  have hs : ∑ y ∈ S, q y = 1 :=
    (Finset.sum_filter_of_ne (fun y _ hy ↦ lt_of_le_of_ne (hq.1 y) (Ne.symm hy))).trans hq.2
  have he y (hy : y ∈ S) := classical_error_bound m hn (b y) (hb y (Finset.mem_filter.mp hy).2)
  calc
    _ ≤ ∑ y ∈ S, q y * phi m (mapError (b y)) :=
      Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (he y hy).1 (hq.1 y)
    _ ≤ _ := (phi_concave m).le_map_sum (fun y _ ↦ hq.1 y) hs (fun y hy ↦ (he y hy).2)

open scoped Classical in
/-- Lemma 8. The single-vector error bound, concavity on the whole unit interval, and the
posterior bound for MAP error. Posteriors are required only at positive weights. -/
theorem lemma_eight (m : ℕ) (hn : Fintype.card X = m + 2) :
    (∀ b ∈ Set.range (simplexCoordinates X), classicalSubentropy b ≤ phi m (mapError b)) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (phi m) ∧
      ∀ (Y : Type*) [Fintype Y] (q : Y → ℝ), q ∈ Set.range (simplexCoordinates Y) →
        ∀ b : Y → X → ℝ, (∀ y, 0 < q y → b y ∈ Set.range (simplexCoordinates X)) →
          (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), q y * classicalSubentropy (b y)) ≤
            phi m (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), q y * mapError (b y)) := by
  exact ⟨fun b hb ↦ (classical_error_bound m hn b hb).1, phi_concave m,
    fun _ _ q hq b hb ↦ posterior_error_bound m hn q hq b hb⟩

open scoped Classical in
/-- Lemma 8 for the Born probabilities and posteriors of an arbitrary finite POVM. -/
theorem measurement_posterior_error_bound {B : Type*} [Fintype B] [DecidableEq B]
    (m : ℕ) (hn : Fintype.card X = m + 2) (A : X → Matrix B B ℂ)
    (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (M : Y → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M) :
    posteriorAverage A M ≤ phi m (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (M y)),
      outcome A (M y) * mapError (posterior A (M y))) := by
  have hG y := (hM.1 y).conjTranspose_mul_mul_same (Quadratic.rowRoot A)
  have hq y : 0 ≤ outcome A (M y) := by
    rw [← mass_effect A hA]
    exact Quadratic.mass_nonneg _ (hG y)
  apply posterior_error_bound m hn (fun y ↦ outcome A (M y))
    (mem_simplexWeights.mpr ⟨hq, sum_outcomes A ht M hM⟩)
  intro y hy
  rw [← posterior_effect A hA]
  apply mem_simplexWeights.mpr
  exact Quadratic.labelPosterior_probability _ (hG y) ((mass_effect A hA _).symm ▸ hy)

end Papers.arxiv_2611_30220.ClassicalCurve
