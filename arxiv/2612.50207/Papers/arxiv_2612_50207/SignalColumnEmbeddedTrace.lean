/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ComplexPrincipalResolventRank
public import Papers.arxiv_2612_50207.ComplexRestorationTrace
public import Papers.arxiv_2612_50207.SignalColumnPencil

/-! # The four projected traces of the padded bulk inverse -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

private def viewMask {p q : ℕ} (i : Fin 2) (z : Fin p ⊕ Fin q) : ℂ :=
  ((Sum.elim (fun _ ↦ if i = 0 then (1:ℝ) else 0) (fun _ ↦ if i = 1 then 1 else 0) z : ℝ) : ℂ)

private theorem complexViewProjection_eq_mask {p q : ℕ} (i : Fin 2) :
    complexViewProjection (p := p) (q := q) i = diagonal (viewMask i) := by
  exact diagonal_map Complex.ofReal_zero

/-- Padding the bulk inverse by a zero signal row and column in each view preserves
each covariance-weighted trace with the original divisor, for arbitrary complex matrices. -/
theorem complexNormalizedTraceMatrix_embed_bulk {p q : ℕ} (n : ℕ)
    (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℂ) :
    complexNormalizedTraceMatrix n (complexEmbedBulk (order p q) D) S =
      complexNormalizedTraceMatrix n D
        (S.submatrix (Sum.map Fin.succ Fin.succ) (Sum.map Fin.succ Fin.succ)) := by
  let b : Fin p ⊕ Fin q → Fin (p+1) ⊕ Fin (q+1) := Sum.map Fin.succ Fin.succ
  have hm (i : Fin 2) : viewMask i ∘ b = viewMask i := by
    funext z
    cases z <;> rfl
  ext i j
  simp only [complexNormalizedTraceMatrix,complexViewProjection_eq_mask]
  apply congrArg ((n:ℂ)⁻¹ * ·)
  have h := trace_diagonal_embed_bulk (order p q) (viewMask i) (viewMask j) D S
  change _ = (diagonal (viewMask i ∘ b) * D * diagonal (viewMask j ∘ b) * S.submatrix b b).trace at h
  rw [hm,hm] at h
  exact h

end Papers.arxiv_2612_50207
