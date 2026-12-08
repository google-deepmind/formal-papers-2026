/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CQStrictBound
public import Papers.arxiv_2611_30220.ConditionalSharpness
public import Papers.arxiv_2611_30220.AncillaRegroup

/-! # Optimal Lipschitz bounds for conditional subentropy (Theorem 14) -/

public section
noncomputable section

namespace Papers.arxiv_2611_30220.ConditionalContinuity

open Matrix Set MixedQubit Measurement
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

omit [Fintype X] [Fintype D] [DecidableEq D] in
theorem blockDiagonal_eq_reindex_joint (A : X → Matrix D D ℂ) :
    blockDiagonal A = reindex (Equiv.prodComm X D) (Equiv.prodComm X D) (jointState A) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : x = y
  · subst y
    simp [Matrix.reindex_apply, jointState]
  · simp [blockDiagonal_apply_ne _ _ _ h, Matrix.reindex_apply, jointState, h]

theorem blockConditionalQ_eq (A : X → Matrix D D ℂ) : blockConditionalQ A = conditionalQ A := by
  rw [blockConditionalQ, conditionalQ, blockDiagonal_eq_reindex_joint, reindex_apply,
    Ancilla.reindex_subentropy]

/-- Theorem 14. The marginal path bounds the change for arbitrary normalized positive
semidefinite blocks. The unit coefficient is strict for distinct joint states and optimal
arbitrarily close to zero in every positive signal dimension with at least two labels. -/
theorem cq_continuity_theorem (X D : Type*) [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] :
    (∀ A B : X → Matrix D D ℂ, (∀ x, (A x).PosSemidef) → (∀ x, (B x).PosSemidef) →
      (∑ x, A x).trace = 1 → (∑ x, B x).trace = 1 →
      let d := traceDistance (jointState A) (jointState B)
      let w := ∫ s in (0 : ℝ)..1, ‖spatialSign (∑ x, blockSegment A B s x)‖
      |conditionalQ B - conditionalQ A| ≤ d * w ∧ d * w ≤ d ∧
        (jointState A ≠ jointState B → |conditionalQ B - conditionalQ A| < d)) ∧
    (2 ≤ Fintype.card X → 1 ≤ Fintype.card D → ∀ c ε : ℝ, c < 1 → 0 < ε →
      ∃ A B : X → Matrix D D ℂ, (∀ x, (A x).PosSemidef) ∧ (∑ x, A x).trace = 1 ∧
        (∀ x, (B x).PosSemidef) ∧ (∑ x, B x).trace = 1 ∧
        let d := traceDistance (jointState A) (jointState B)
        d ∈ Ioo 0 ε ∧ c * d < |conditionalQ A - conditionalQ B|) ∧
    (Fintype.card X = 1 → ∀ A : X → Matrix D D ℂ, conditionalQ A = 0) := by
  refine ⟨?_, fun hn hd _ _ hc he ↦ cq_lipschitz_sharp_near_zero hn hd hc he,
    fun hn A ↦ conditional_one_label A hn⟩
  intro A B ha hb hta htb
  have h := cq_path_bound A B ha hb hta htb
  have hs := cq_subentropy_lt_traceDistance A B ha hb hta htb
  dsimp only at h ⊢
  rw [blockConditionalQ_eq, blockConditionalQ_eq, blockDiagonal_eq_reindex_joint A,
    blockDiagonal_eq_reindex_joint B, traceDistance_reindex] at h hs
  refine ⟨h.1, h.2, fun hne ↦ hs ?_⟩
  exact fun he ↦ hne ((Matrix.reindex _ _).injective he)

end Papers.arxiv_2611_30220.ConditionalContinuity
