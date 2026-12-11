/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LTCFamily
public import Papers.arxiv_2609_32357.StableApproximability

/-! # The systematic LTC family and stable approximability -/

namespace Papers.arxiv_2609_32357

public section

open PaperLib.InformationTheory.GoodLocallyTestableCode
  (hasGoodBoundedDegreeBinaryLTCFamily_of_leftRightCayley)

/-- Lemma 4.14. Good binary linear LTCs give a bounded-degree systematic ternary family. -/
theorem boundedDegree_systematic_parityLTC_exists : HasSystematicParityLTCFamily :=
  hasSystematicParityLTCFamily_of_goodBoundedDegreeBinaryLTCFamily
    hasGoodBoundedDegreeBinaryLTCFamily_of_leftRightCayley

/-- Proposition 4.11. Approximating the parity language has linear average sensitivity
on a satisfiable sparse instance of each size in an unbounded set. -/
theorem parity_approximability_lower_bound_complete :
    ∃ (ε c : ℝ) (D₀ : ℕ) (N : Set ℕ), 0 < ε ∧ ε < 1 ∧ 0 < c ∧ 1 ≤ D₀ ∧
      (∀ t : ℕ, ∃ s ∈ N, t ≤ s) ∧
      ∀ A : Algorithm, Approximates A parityLanguage ε → ∀ s ∈ N,
        ∃ (V : Type) (fV : Fintype V) (eV : DecidableEq V) (I : Instance V),
          @Fintype.card V fV = s ∧ I.card ≤ D₀ * s ∧ I.Over parityLanguage ∧
            I.Satisfiable ∧ c * s ≤ @averageSensitivity A V fV eV I :=
  parity_approximability_lower_bound boundedDegree_systematic_parityLTC_exists

/-- Theorem 4.1. The two alternatives for stable approximability are exhaustive and exclusive. -/
theorem stableApproximabilityDichotomy_complete (Γ : Language) (hΓ : Γ.WellFormed) :
    (StableApproximability Γ ∨ UnstableApproximability Γ) ∧
      ¬ (StableApproximability Γ ∧ UnstableApproximability Γ) :=
  stableApproximabilityDichotomy boundedDegree_systematic_parityLTC_exists Γ hΓ

end

end Papers.arxiv_2609_32357
