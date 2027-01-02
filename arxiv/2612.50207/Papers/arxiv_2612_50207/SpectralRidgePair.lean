/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingRootTrial
public import Papers.arxiv_2612_50207.TrainingMomentIdentity
import Mathlib.Tactic

/-! # The ridge CCA objective on a leading pair -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The signed sample ridge CCA objective evaluated at the two coefficient vectors. -/
noncomputable def ridgePairObjective (S : Matrix I I ℝ) (z : ℝ × ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) : ℝ :=
  (a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b)) /
    (√(a ⬝ᵥ ((S.toBlocks₁₁ + z.1 • 1) *ᵥ a)) * √(b ⬝ᵥ ((S.toBlocks₂₂ + z.2 • 1) *ᵥ b)))

/-- Positive rescaling of either coefficient vector preserves the signed ridge CCA objective. -/
theorem ridgePairObjective_smul_of_pos (S : Matrix I I ℝ) (z : ℝ × ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ridgePairObjective S z (c • a) (d • b) = ridgePairObjective S z a b := by
  have scale {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (r : ℝ) (hr : 0 < r) :
      √((r • v) ⬝ᵥ (A *ᵥ (r • v))) = r * √(v ⬝ᵥ (A *ᵥ v)) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  unfold ridgePairObjective
  rw [scale _ _ c hc, scale _ _ d hd]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc d c, mul_comm d c, show ∀ u v : ℝ, c * u * (d * v) = (c * d) * (u * v) by
    intro u v; ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hc.ne' hd.ne')

/-- Every normalized leading direction with a positive root attains the signed ridge objective.
The two blocks are nonzero, and the absolute objective of every competing pair is bounded by
the objective of these blocks, also when the leading root is repeated. -/
theorem IsNormalizedLeadingRidgeDirection.maximizes_ridgePairObjective
    {S : Matrix I I ℝ} {dim : 2 ≤ Fintype.card I} {z : ℝ × ℝ} {w : I → ℝ}
    (hw : IsNormalizedLeadingRidgeDirection S dim z w) (hS : S.PosSemidef)
    (hx : 0 < z.1) (hy : 0 < z.2)
    (hs : 0 < selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S) :
    let a := w ∘ Sum.inl
    let b := w ∘ Sum.inr
    a ≠ 0 ∧ b ≠ 0 ∧ ridgePairObjective S z a b =
      selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S ∧
      ∀ a' b', a' ≠ 0 → b' ≠ 0 → |ridgePairObjective S z a' b'| ≤ ridgePairObjective S z a b := by
  intro a b
  let s := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S
  have hm := hw.trainingScoreCovariance_eq hS.isHermitian hs
  have hx' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hm
  have hy' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hm
  have hxy := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hm
  change a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) = 1/2-z.1*‖toLp 2 a‖^2 at hx'
  change b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) = 1/2-z.2*‖toLp 2 b‖^2 at hy'
  change a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) = s/2 at hxy
  have hn : a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) ≠ 0 := hxy ▸ (half_pos hs).ne'
  have ha : a ≠ 0 := fun h ↦ hn (by simp [h])
  have hb : b ≠ 0 := fun h ↦ hn (by simp [h])
  have heq : ridgePairObjective S z a b = s := by
    simp only [ridgePairObjective, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, dot_self_eq_normSq, hx', hy', sub_add_cancel, hxy,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  refine ⟨ha, hb, heq, ?_⟩
  intro u v hu hv
  rw [heq]
  simpa only [ridgePairObjective, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dot_self_eq_normSq, abs_div,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using
    trialObjective_le_leadingRidgeRoot S hS dim hx hy hu hv

end Papers.arxiv_2612_50207
