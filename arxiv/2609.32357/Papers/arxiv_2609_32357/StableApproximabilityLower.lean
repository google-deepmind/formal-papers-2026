/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.AffineExpressibility
public import Papers.arxiv_2609_32357.ParityTransfer
public import Papers.arxiv_2609_32357.ParityWidth
public import Papers.arxiv_2609_32357.PPWidthTransfer

/-!
# Bounded width and the approximability lower bound

The Boolean width classes and the linear sensitivity bound for languages outside them.
-/

namespace Papers.arxiv_2609_32357

public section

/-- Proposition 2.9. The five classes are exactly the well-formed Boolean languages
of bounded width. -/
theorem boundedWidth_iff_widthClass (Γ : Language) (hΓ : Γ.WellFormed) :
    Γ.BoundedWidth ↔ Γ.WidthClass := by
  refine ⟨fun h => ?_, Language.boundedWidth_of_widthClass⟩
  by_contra hn
  apply parityLanguage_not_boundedWidth
  apply Language.boundedWidth_of_equalityFreePPDefines h
  intro R hR
  simp only [parityLanguage, Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl
  · exact Language.parity_equalityFreePPDefines_of_not_widthClass hΓ hn false
  · exact Language.parity_equalityFreePPDefines_of_not_widthClass hΓ hn true

/-- The constant-accuracy, linear-sensitivity alternative of Theorem 4.1. -/
@[expose] def UnstableApproximability (Γ : Language) : Prop :=
  ¬ Γ.BoundedWidth ∧
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
      ∃ sizes : Set ℕ, (∀ m, ∃ n ∈ sizes, m ≤ n) ∧
        ∀ A : Algorithm, Approximates A Γ ε → ∀ n ∈ sizes,
          ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (I : Instance V),
            Fintype.card V = n ∧ I.Over Γ ∧ I.Satisfiable ∧
              C * n ≤ averageSensitivity A I

/-- Theorem 4.1(ii), using the bounded-degree systematic LTC existence premise. -/
theorem unstableApproximability_of_not_boundedWidth
    (hLTC : HasSystematicParityLTCFamily) {Γ : Language}
    (hΓ : Γ.WellFormed) (hWidth : ¬ Γ.BoundedWidth) : UnstableApproximability Γ := by
  have hPP : ∀ R ∈ parityLanguage, Γ.PPDefines R := by
    intro R hR
    simp only [parityLanguage, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · exact Language.ppDefines_selfDual_affine hΓ hWidth
        (parityRelation_nonempty false) (parityRelation_isSelfDual false)
        (parityRelation_affine false)
    · exact Language.ppDefines_selfDual_affine hΓ hWidth
        (parityRelation_nonempty true) (parityRelation_isSelfDual true)
        (parityRelation_affine true)
  obtain ⟨ε, C, _, N, hε, hε₁, hC, _, hlower⟩ :=
    sparse_approximation_lower_of_parity_ppDefines hLTC hPP
  refine ⟨hWidth, ε, C, hε, hε₁, hC, N, hlower.2.1, fun A hA n hn => ?_⟩
  obtain ⟨V, fV, eV, I, hcard, _, hI, hSat, hSens⟩ := hlower.2.2 A hA n hn
  exact ⟨V, fV, eV, I, hcard, hI, hSat, hSens⟩

end

end Papers.arxiv_2609_32357
