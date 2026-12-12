/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BijunctiveApproximation
public import Papers.arxiv_2609_32357.BijunctivePathBounds
public import Papers.arxiv_2609_32357.BijunctivePruning
public import Papers.arxiv_2609_32357.NestedRetentionAveraging
import Mathlib.Tactic

/-!
# Average sensitivity of the bijunctive algorithm

The two comparisons retain either a winning implication path or its set of
feasible starting literals. The latter comparison telescopes via the expected
harmonic number of positive-score feasible roots.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem nested_sum_le {I E T : Instance V} (hE : E ≤ I) (hT : T ≤ I - E) :
    E + T ≤ I := by
  calc
    E + T ≤ E + (I - E) := add_le_add_right hT E
    _ = I := by rw [add_comm, Multiset.add_sub_cancel hE]

/-- The paper's bijunctive algorithm has sensitivity bounded by an explicit multiple
of `(1 + log (2n)) / ε`. -/
theorem bijunctiveRetentionAlgorithm_averageSensitivity_le {Γ : Language}
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (b : ℕ) (hb : 0 < b)
    (hF : ∀ R ∈ Γ, ∀ x, x ∈ R.tuples ↔ ∀ C ∈ present R, C.Holds x)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (I : Instance V) (hI : I.Over Γ)
    (hSat : I.Satisfiable) (hn : 2 ≤ Fintype.card V) :
    averageSensitivity (bijunctiveRetentionAlgorithm present b hb ε hε hε') I ≤
      2 * (Γ.maxArity : ℝ) * (b + 1) * ((1 + Real.log (2 * (Fintype.card V : ℝ))) / ε) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let U := I.nonisolatedVariables
  let a := 1 - ε / 2
  let β := ε / (2 * (b : ℝ))
  let H := 1 + Real.log (Fintype.card (SignedLiteral V))
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hβ : 0 < β := div_pos hε (by positivity)
  have hH : 0 ≤ H := by
    apply add_nonneg zero_le_one (Real.log_nonneg _)
    exact_mod_cast Fintype.card_pos (α := SignedLiteral V)
  let μ (E T : Instance V) := E.bijunctiveShiftLaw (E + T) present hβ
  let pot (E T : Instance V) := E.bijunctivePruningPotential (E + T) present β U
  have hpath (E : Instance V) (hE : E ≤ I) (T : Instance V) (hT : T ≤ I - E) :
      (E.map fun c => wasserstein (μ E T) (μ (E.erase c) (c ::ₘ T))).sum ≤
        (U.card : ℝ) * (H / β) := by
    have hET := Instance.satisfiable_of_le (nested_sum_le hE hT) hSat
    calc
      _ = (E.map fun c => wasserstein
          (Instance.bijunctiveShiftLaw (E.erase c) (E + T) present hβ)
          (E.bijunctiveShiftLaw (E + T) present hβ)).sum := by
        apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
        intro c hc
        have heq : E.erase c + (c ::ₘ T) = E + T := by
          rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hc]
        simp only [μ, heq, wasserstein_comm]
      _ ≤ (E.nonisolatedVariables.card : ℝ) * (H / β) :=
        Instance.sum_wasserstein_bijunctive_paths_le hET present hβ
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Instance.nonisolatedVariables_mono hE)))
        (div_nonneg hH hβ.le)
  have hprune (E : Instance V) (hE : E ≤ I) (c : Constraint V) (hc : c ∈ I - E)
      (T : Instance V) (hT : T ≤ (I - E).erase c) :
      wasserstein (μ E (c ::ₘ T)) (μ E T) ≤ pot E (c ::ₘ T) - pot E T := by
    have hcT : c ::ₘ T ≤ I - E := by
      exact (Multiset.cons_erase hc) ▸ Multiset.cons_le_cons c hT
    have hK := nested_sum_le hE hcT
    rw [wasserstein_comm]
    exact wasserstein_bijunctive_pruning_le le_self_add
      (add_le_add_right (Multiset.le_cons_self T c) E)
      (Instance.satisfiable_of_le hK hSat)
      (fun d hd => hF _ (hI d (Multiset.mem_of_le hE hd))) hβ
      (Instance.nonisolatedVariables_mono hK)
  have hrange (E : Instance V) (_ : E ≤ I) :
      pot E (I - E) - pot E 0 ≤ (U.card : ℝ) * H := by
    have h₁ := (E.bijunctivePruningPotential_bounds (E + (I - E)) present hβ U).2
    have h₂ := (E.bijunctivePruningPotential_bounds (E + (0 : Instance V)) present hβ U).1
    change pot E (I - E) ≤ 0 at h₁
    change -((U.card : ℝ) * H) ≤ pot E 0 at h₂
    linarith
  have hsum := sum_wasserstein_nestedRetention_erase_le I ha ha' μ pot
    ((U.card : ℝ) * (H / β)) ((U.card : ℝ) * H) hpath hprune hrange
  have hHeq : H = 1 + Real.log (2 * (Fintype.card V : ℝ)) := by
    simp [H, SignedLiteral, Fintype.card_prod, mul_comm]
  have hratio : H / β + H / (1 - a) = 2 * (b + 1) * (H / ε) := by
    have hdiff : 1 - a = ε / 2 := by dsimp [a]; ring
    rw [hdiff]
    dsimp [β]
    have hb' : (b : ℝ) ≠ 0 := by positivity
    field_simp
  by_cases hzero : I = 0
  · subst I
    rw [averageSensitivity_empty]
    rw [← hHeq]
    positivity
  have hcard : (0 : ℝ) < Multiset.card I := by exact_mod_cast Multiset.card_pos.mpr hzero
  have hU : (U.card : ℝ) ≤ (Γ.maxArity : ℝ) * I.card := by
    exact_mod_cast Instance.nonisolatedVariables_card_le hI
  rw [averageSensitivity_eq_div _ _ hzero, ← hHeq, div_le_iff₀ hcard]
  calc
    _ ≤ (U.card : ℝ) * (H / β) + (U.card : ℝ) * H / (1 - a) := hsum
    _ = (U.card : ℝ) * (2 * (b + 1) * (H / ε)) := by
      rw [← hratio]
      ring
    _ ≤ ((Γ.maxArity : ℝ) * I.card) * (2 * (b + 1) * (H / ε)) :=
      mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := by ring

/-- Theorem 4.9. The algorithm with fixed binary presentations simultaneously
approximates the language and has logarithmic average sensitivity. -/
theorem bijunctiveRetentionAlgorithm_guarantees {Γ : Language}
    (present : (R : BooleanRelation) → List (BinaryClause (Fin R.arity))) (b : ℕ) (hb : 0 < b)
    (hF : ∀ R ∈ Γ, ∀ x, x ∈ R.tuples ↔ ∀ C ∈ present R, C.Holds x)
    (hcount : ∀ R ∈ Γ, (present R).length ≤ b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    Approximates (bijunctiveRetentionAlgorithm present b hb ε hε hε') Γ ε ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] (I : Instance W),
        I.Over Γ → I.Satisfiable → 2 ≤ Fintype.card W →
          averageSensitivity (bijunctiveRetentionAlgorithm present b hb ε hε hε') I ≤
            2 * (Γ.maxArity : ℝ) * (b + 1) * ((1 + Real.log (2 * (Fintype.card W : ℝ))) / ε) :=
  ⟨bijunctiveRetentionAlgorithm_approximates present b hb hF hcount ε hε hε',
    bijunctiveRetentionAlgorithm_averageSensitivity_le present b hb hF hε hε'⟩

end

end

end Papers.arxiv_2609_32357
