/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctivePathStability
public import Papers.arxiv_2609_32357.BijunctiveShiftLaw
public import Papers.arxiv_2609_32357.ExponentialMaximum

/-!
# Expected cost of implication-path changes

Summing the deterministic path-deletion bound and using the exponential
maximum estimate controls the first comparison in the bijunctive proof.
-/

namespace Papers.arxiv_2609_32357

public section

open MeasureTheory

private theorem integrable_multiset_map_sum {Ω C : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Multiset C) (f : C → Ω → ℝ) (hf : ∀ c, Integrable (f c) μ) :
    Integrable (fun ω => (S.map fun c => f c ω).sum) μ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons c S ih => simpa only [Multiset.map_cons, Multiset.sum_cons] using (hf c).fun_add ih

/-- Integrating a sum over multiset occurrences exchanges the finite sum and integral. -/
theorem integral_multiset_map_sum {Ω C : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Multiset C) (f : C → Ω → ℝ) (hf : ∀ c, Integrable (f c) μ) :
    (∫ ω, (S.map fun c => f c ω).sum ∂μ) = (S.map fun c => ∫ ω, f c ω ∂μ).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons c S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add (hf c) (integrable_multiset_map_sum μ S f hf), ih]

/-- With the feasible-root set fixed, the total Wasserstein change over possible path deletions
is controlled by the maximum shift times the number of nonisolated variables. -/
theorem Instance.sum_wasserstein_bijunctive_paths_le {V : Type} [Fintype V] [Nonempty V]
    [DecidableEq V] {I J : Instance V} (hJ : J.Satisfiable)
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) {β : ℝ} (hβ : 0 < β) :
    (I.map fun c => wasserstein (Instance.bijunctiveShiftLaw (I.erase c) J present hβ)
      (I.bijunctiveShiftLaw J present hβ)).sum ≤
        (I.nonisolatedVariables.card : ℝ) *
          ((1 + Real.log (Fintype.card (SignedLiteral V))) / β) := by
  let μ := expShiftLaw (SignedLiteral V) β
  let _ : IsProbabilityMeasure μ := expShiftLaw_isProbabilityMeasure _ hβ
  let d (c : Constraint V) (δ : SignedLiteral V → ℝ) : ℝ :=
    hammingDist (Instance.bijunctiveAssignment (I.erase c) J present δ)
      (I.bijunctiveAssignment J present δ)
  have hd (c : Constraint V) : Integrable (d c) μ :=
    integrable_hammingDist_of_measurable μ (Instance.measurable_bijunctiveAssignment _ _ _)
      (Instance.measurable_bijunctiveAssignment _ _ _)
  have hsum : Integrable (fun δ => (I.map fun c => d c δ).sum) μ := by
    exact integrable_multiset_map_sum μ I d hd
  have hmax := expShiftMaximum_integrable (ι := SignedLiteral V) hβ
  calc
    _ ≤ (I.map fun c => ∫ δ, d c δ ∂μ).sum := Multiset.sum_map_le_sum_map _ _
      (fun c _ => wasserstein_bijunctiveShiftLaw_le (I.erase c) J I J present hβ)
    _ = ∫ δ, (I.map fun c => d c δ).sum ∂μ := (integral_multiset_map_sum μ I d hd).symm
    _ ≤ ∫ δ, (I.nonisolatedVariables.card : ℝ) * expShiftMaximum δ ∂μ := by
      apply integral_mono_ae hsum (hmax.const_mul _)
      filter_upwards [expShiftLaw_ae_pos (ι := SignedLiteral V) hβ] with δ hδ
      exact Instance.sum_hammingDist_bijunctive_paths_le hJ hδ (expShiftMaximum δ)
        (le_expShiftMaximum δ)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (expShiftMaximum_expectation_le hβ) (Nat.cast_nonneg _)

end

end Papers.arxiv_2609_32357
