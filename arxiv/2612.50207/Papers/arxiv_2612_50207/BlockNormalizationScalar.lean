/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BlockNormalization

/-! # Block normalization under a scalar change of eigenvector -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace

/-- Rescaling a joint vector by a nonzero real number changes its separately
normalized blocks by a single common sign. -/
theorem normalizeBlocks_smul_eq_or_neg {p q : ℕ} (w : Fin p ⊕ Fin q → ℝ) {c : ℝ} (hc : c ≠ 0) :
    normalizeBlocks (c • w) = normalizeBlocks w ∨
    normalizeBlocks (c • w) = -normalizeBlocks w := by
  rcases lt_or_gt_of_ne hc with h | h
  · right
    funext i
    rcases i with i | i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i)
        (normalize_smul_of_neg h (toLp 2 (w ∘ Sum.inl)))
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i)
        (normalize_smul_of_neg h (toLp 2 (w ∘ Sum.inr)))
  · left
    funext i
    rcases i with i | i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i)
        (normalize_smul_of_pos h (toLp 2 (w ∘ Sum.inl)))
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i)
        (normalize_smul_of_pos h (toLp 2 (w ∘ Sum.inr)))

/-- At a nonzero ridge root with a positive definite metric, both coefficient
blocks are nonzero, so separately normalizing them gives two unit vectors. -/
theorem hasUnitBlocks_of_ridge_eigenvector {p q : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    {B : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hB : B.PosDef)
    {t : ℝ} (ht : t ≠ 0) (w : Fin p ⊕ Fin q → ℝ) (hw : w ≠ 0)
    (he : ridgeCrossMatrix S *ᵥ w = t • (B *ᵥ w)) : HasUnitBlocks (normalizeBlocks w) := by
  have hpos : 0 < w ⬝ᵥ (B *ᵥ w) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hw
  have hcross : w ⬝ᵥ (ridgeCrossMatrix S *ᵥ w) ≠ 0 := by
    rw [he, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero ht hpos.ne'
  have hx : w ∘ Sum.inl ≠ 0 := by
    intro h
    exact hcross (by simp [ridgeCrossMatrix, fromBlocks_mulVec, dotProduct_block, h])
  have hy : w ∘ Sum.inr ≠ 0 := by
    intro h
    exact hcross (by simp [ridgeCrossMatrix, fromBlocks_mulVec, dotProduct_block, h])
  exact ⟨norm_normalize (x := toLp 2 (w ∘ Sum.inl)) (fun h ↦ hx (congrArg ofLp h)),
    norm_normalize (x := toLp 2 (w ∘ Sum.inr)) (fun h ↦ hy (congrArg ofLp h))⟩

end Papers.arxiv_2612_50207
