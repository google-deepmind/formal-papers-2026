/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorRidgeIdentity
import Mathlib.Tactic

/-! # The ridge pencil at the penalties shifted by a posterior eigenvalue -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

private theorem ridgeMatrix_common_shift (S : M) (x y ε : ℝ) :
    ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x - ε) (y - ε) =
      ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - ε • 1 := by
  ext (i | i) (j | j) <;> simp [ridgeMatrix, Matrix.one_apply]
  all_goals split_ifs <;> simp_all
  all_goals ring

variable (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (γx γy ρ κ : ℝ)
local notation "ε" => ((1 - ρ ^ 2) * κ / ρ ^ 2)
local notation "Bshift" => ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂
  (oracleRidgePenalty γx ρ - ε) (oracleRidgePenalty γy ρ - ε)
local notation "K" => posteriorOracleMatrix S γx γy ρ

/-- Subtracting the same amount from the two oracle penalties changes the posterior
matrix on the other side of the identity from `K` to `K − κ I`. -/
theorem posterior_shifted_ridge_identity (hρ : ρ ≠ 0) (hr : 1 - ρ ^ 2 ≠ 0) :
    ρ • Bshift - ridgeCrossMatrix S = ((1 - ρ ^ 2) / ρ) • (K - κ • 1) := by
  have hε : ρ * ε = ((1 - ρ ^ 2) / ρ) * κ := by
    field_simp [hρ]
  rw [ridgeMatrix_common_shift]
  simp only [smul_sub, smul_smul, hε]
  rw [sub_right_comm, oracle_ridge_pencil_identity S γx γy ρ hρ hr]

/-- A vector solves the posterior eigenvalue equation at κ exactly when the same
vector solves the shifted ridge pencil at ρ. This includes κ = 0. -/
theorem posterior_eigenpair_iff_shifted_ridge_equation (hρ : ρ ≠ 0) (hr : 1 - ρ ^ 2 ≠ 0)
    (w : I → ℝ) :
    K *ᵥ w = κ • w ↔ ridgeCrossMatrix S *ᵥ w = ρ • (Bshift *ᵥ w) := by
  have hm := congrArg (fun A : M ↦ A *ᵥ w) (posterior_shifted_ridge_identity S γx γy ρ κ hρ hr)
  change (ρ • Bshift - ridgeCrossMatrix S) *ᵥ w = (((1 - ρ ^ 2) / ρ) • (K - κ • 1)) *ᵥ w at hm
  simp only [sub_mulVec, smul_mulVec, one_mulVec] at hm
  constructor
  · intro hw
    rw [hw, sub_self, smul_zero] at hm
    exact (sub_eq_zero.mp hm).symm
  · intro hw
    rw [← hw, sub_self] at hm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hm.symm).resolve_left (div_ne_zero hr hρ))

/-- A nonzero posterior eigenvector witnesses the signed root ρ of the shifted
pencil. Its position among the ordered roots depends on the spectrum of K. -/
theorem isRidgeRoot_of_posterior_eigenpair (hρ : ρ ≠ 0) (hr : 1 - ρ ^ 2 ≠ 0)
    (w : I → ℝ) (hw : w ≠ 0) (he : K *ᵥ w = κ • w) :
    IsRidgeRoot S (oracleRidgePenalty γx ρ - ε) (oracleRidgePenalty γy ρ - ε) ρ :=
  ⟨w, hw, (posterior_eigenpair_iff_shifted_ridge_equation S γx γy ρ κ hρ hr w).mp he⟩

/-- In the spherical model, both shifted oracle penalties are positive exactly when
the posterior eigenvalue is smaller than both aspect ratios. -/
theorem shifted_oracle_penalties_pos_iff (γx γy ρ κ : ℝ) (hρ : ρ ≠ 0) (hr : |ρ| < 1) :
    (0 < oracleRidgePenalty γx ρ - (1 - ρ ^ 2) * κ / ρ ^ 2 ∧
     0 < oracleRidgePenalty γy ρ - (1 - ρ ^ 2) * κ / ρ ^ 2) ↔ κ < min γx γy := by
  have hc : 0 < (1 - ρ ^ 2) / ρ ^ 2 :=
    div_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hr)) (sq_pos_of_ne_zero hρ)
  have hpen (γ : ℝ) : oracleRidgePenalty γ ρ - (1 - ρ ^ 2) * κ / ρ ^ 2 =
      (γ - κ) * ((1 - ρ ^ 2) / ρ ^ 2) := by
    unfold oracleRidgePenalty
    ring
  rw [hpen, hpen, mul_pos_iff_of_pos_right hc, mul_pos_iff_of_pos_right hc, sub_pos,
    sub_pos, lt_min_iff]

end Papers.arxiv_2612_50207
