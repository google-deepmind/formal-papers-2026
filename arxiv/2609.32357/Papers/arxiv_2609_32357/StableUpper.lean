/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ExactUpper
public import Papers.arxiv_2609_32357.Sensitivity

/-!
# Upper bound on average sensitivity for solving Boolean CSPs

The deterministic assignments of section 3.1 have sensitivity at most the
maximum relation arity, uniformly over satisfiable instances of the language.
-/

namespace Papers.arxiv_2609_32357

public section

/-- The stable-solvability upper bound for the four classes of Proposition 2.6. -/
theorem stableSolvability_of_structural {Γ : Language} (hΓ : Γ.Structural) :
    ∃ A : DeterministicAlgorithm, Solves A.toAlgorithm Γ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V), I.Over Γ → I.Satisfiable →
        averageSensitivity A.toAlgorithm I ≤ (Γ.maxArity : ℝ) := by
  have hArity : (0 : ℝ) ≤ Γ.maxArity := Nat.cast_nonneg _
  have valid (bias : Bool) (h : Γ.ValidAt bias) :
      ∃ A : DeterministicAlgorithm, Solves A.toAlgorithm Γ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V), I.Over Γ → I.Satisfiable →
          averageSensitivity A.toAlgorithm I ≤ (Γ.maxArity : ℝ) := by
    let A : DeterministicAlgorithm := fun _ _ => bias
    refine ⟨A, (deterministic_solves_iff A Γ).mpr ?_, fun I _ _ => ?_⟩
    · intro _ _ _ I hI _
      exact Instance.constant_isSolution h hI
    · apply averageSensitivity_toAlgorithm_le A I _ hArity
      intro _ _
      simpa only [A, hammingDist_self, Nat.cast_zero] using hArity
  have strict (bias : Bool) (h : Γ.StrictlyEssential bias) :
      ∃ A : DeterministicAlgorithm, Solves A.toAlgorithm Γ ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V), I.Over Γ → I.Satisfiable →
          averageSensitivity A.toAlgorithm I ≤ (Γ.maxArity : ℝ) := by
    let A : DeterministicAlgorithm := fun I => I.pinAssignment bias
    refine ⟨A, (deterministic_solves_iff A Γ).mpr ?_, fun I hI _ => ?_⟩
    · intro _ _ _ I hI hSat
      exact Instance.pinAssignment_isSolution h hI hSat
    · apply averageSensitivity_toAlgorithm_le A I _ hArity
      intro c hc
      exact Nat.cast_le.mpr ((I.hammingDist_pinAssignment_erase_le c bias).trans
        (Language.arity_le_maxArity (hI c hc)))
  rcases hΓ with h | h | h | h
  · exact valid false h
  · exact valid true h
  · exact strict true h
  · exact strict false h

end

end Papers.arxiv_2609_32357
