/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MeasurementPosteriors
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Attainment of the optimal guessing probability

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Set Quadratic
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B]

/-- Success probability of a label-indexed POVM on subnormalized signal states. -/
@[expose] def success (A M : X → Matrix B B ℂ) : ℝ := ∑ x, (M x * A x).trace.re

/-- The optimal success probability over all label-indexed POVMs. -/
@[expose] def guessingProbability (A : X → Matrix B B ℂ) : ℝ :=
  sSup (success A '' {M | QuantumCounterexample.IsPOVM M})

omit [Fintype B] in
theorem isCompact_effect_interval [Finite B] :
    IsCompact (Icc (0 : Matrix B B ℂ) 1) := by
  let := Fintype.ofFinite B
  let := FiniteDimensional.proper ℂ (Matrix B B ℂ)
  apply (isCompact_closedBall (0 : Matrix B B ℂ) 1).of_isClosed_subset isClosed_Icc
  intro A hA
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1).2 hA.2

omit [Fintype B] in
theorem isCompact_labelled_povms [Finite B] :
    IsCompact {M : X → Matrix B B ℂ | (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1} := by
  have hc := isCompact_pi_infinite (fun _ : X ↦ isCompact_effect_interval (B := B))
  apply hc.of_isClosed_subset
  · change IsClosed ({M : X → Matrix B B ℂ | ∀ x, (M x).PosSemidef} ∩ {M | ∑ x, M x = 1})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro x
      simpa only [← Matrix.nonneg_iff_posSemidef] using
        (isClosed_le continuous_const (continuous_apply x) :
          IsClosed {M : X → Matrix B B ℂ | 0 ≤ M x})
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro M hM x
    refine ⟨(hM.1 x).nonneg, ?_⟩
    rw [← hM.2]
    exact Finset.single_le_sum (fun y _ ↦ (hM.1 y).nonneg) (Finset.mem_univ x)

private theorem compact_success (A : X → Matrix B B ℂ) :
    IsCompact (success A '' {M | QuantumCounterexample.IsPOVM M}) := by
  apply isCompact_labelled_povms.image
  unfold success
  fun_prop

theorem success_le_guessing (A M : X → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M) :
    success A M ≤ guessingProbability A :=
  le_csSup (compact_success A).bddAbove ⟨M, hM, rfl⟩

/-- In finite dimension the supremum is attained by a POVM with one effect per label. -/
theorem exists_optimal (i : X) (A : X → Matrix B B ℂ) :
    ∃ M, QuantumCounterexample.IsPOVM M ∧ success A M = guessingProbability A := by
  classical
  let E (x : X) : Matrix B B ℂ := if x = i then 1 else 0
  have hE : QuantumCounterexample.IsPOVM E := by
    constructor
    · intro x
      by_cases hx : x = i <;> simp [E, hx, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
    · simp [E]
  exact (compact_success A).sSup_mem ⟨success A E, E, hE, rfl⟩

omit [DecidableEq B] in
theorem diagonal_le_outcome (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (F : Matrix B B ℂ) (hF : F.PosSemidef) (x : X) : (F * A x).trace.re ≤ outcome A F := by
  classical
  rw [← labelMass_effectGram A hA, ← mass_effect A hA, ← sum_labelMass]
  exact Finset.single_le_sum (fun j _ ↦ labelMass_nonneg _ (hF.conjTranspose_mul_mul_same _) j)
    (Finset.mem_univ x)

theorem sum_outcomes {Y : Type*} [Fintype Y] (A : X → Matrix B B ℂ) (ht : (∑ x, A x).trace = 1)
    (M : Y → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M) :
    ∑ y, outcome A (M y) = 1 := by
  simp only [outcome, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2,
    Matrix.one_mul, ht, Complex.one_re]

theorem perfect_iff_attained (i : X) (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (ht : (∑ x, A x).trace = 1) :
    guessingProbability A = 1 ↔ ∃ M, QuantumCounterexample.IsPOVM M ∧ success A M = 1 := by
  obtain ⟨N, hN, he⟩ := exists_optimal i A
  refine ⟨fun h ↦ ⟨N, hN, he.trans h⟩, ?_⟩
  rintro ⟨M, hM, h⟩
  apply le_antisymm
  · rw [← he, ← sum_outcomes A ht N hN]
    exact Finset.sum_le_sum (fun x _ ↦ diagonal_le_outcome A hA _ (hN.1 x) x)
  · exact h ▸ le_csSup (compact_success A).bddAbove ⟨M, hM, rfl⟩

end Papers.arxiv_2611_30220.Measurement
