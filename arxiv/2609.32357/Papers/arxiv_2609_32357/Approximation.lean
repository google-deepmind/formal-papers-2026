/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Sensitivity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Approximation guarantees for exact solvers

The zero-valid and one-valid cases of the upper bound in Section 4 of arXiv:2609.32357v1
use the corresponding constant assignment and have zero average sensitivity.
-/

namespace Papers.arxiv_2609_32357

public section

theorem Instance.violations_eq_zero_of_isSolution {V : Type} {I : Instance V} {x : V → Bool}
    (hx : I.IsSolution x) : I.violations x = 0 := by
  have h : I.filter (fun c => ¬ c.Satisfies x) = 0 :=
    Multiset.filter_eq_nil.mpr (fun c hc hbad => hbad (hx c hc))
  simp [Instance.violations, h]

/-- Exact solution laws have zero expected violations on satisfiable instances. -/
theorem Solves.approximates {A : Algorithm} {Γ : Language} (hA : Solves A Γ)
    {ε : ℝ} (hε : 0 ≤ ε) : Approximates A Γ ε := by
  intro V _ _ I hΓ hsat
  have hzero : ∀ᵐ x ∂(A I).measure, (I.violations (Hamming.ofHamming x) : ℝ) = 0 := by
    exact (hA I hΓ hsat).mono fun _ hx => by
      rw [Instance.violations_eq_zero_of_isSolution hx, Nat.cast_zero]
  unfold expectedViolations
  rw [MeasureTheory.integral_congr_ae hzero, MeasureTheory.integral_zero]
  exact mul_nonneg hε (Nat.cast_nonneg _)

/-- An assignment constant at a valid value solves every instance and never changes after a
deletion. This covers the zero-valid and one-valid cases of the approximability upper bound. -/
theorem Language.ValidAt.approximation {Γ : Language} {b : Bool} (hΓ : Γ.ValidAt b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A : Algorithm, Approximates A Γ ε ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V), averageSensitivity A I = 0 := by
  let A : DeterministicAlgorithm := fun _ _ => b
  have hA : Solves A.toAlgorithm Γ := by
    apply (deterministic_solves_iff A Γ).mpr
    intro V _ _ I hI _ c hc
    exact hΓ c.relation (hI c hc)
  refine ⟨A.toAlgorithm, hA.approximates hε, ?_⟩
  intro V _ _ I
  refine le_antisymm (averageSensitivity_toAlgorithm_le A I 0 le_rfl ?_) (by
    exact averageSensitivity_nonneg A.toAlgorithm I)
  intro c _
  change (hammingDist (fun _ : V => b) (fun _ => b) : ℝ) ≤ 0
  simp

end

end Papers.arxiv_2609_32357
