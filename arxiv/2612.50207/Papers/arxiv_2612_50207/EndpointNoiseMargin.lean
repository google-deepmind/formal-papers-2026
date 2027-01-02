/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # A fixed gap below one for the noise roots on a bounded design -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "K" => Fin p ⊕ Fin q

/-- A bound on the scaled design norm gives an upper bound on the noise ridge metric,
with the original Gram divisor even when the number of rows differs from n. -/
theorem bulk_metric_upper_of_design_bound (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M) :
    let S := bulkGram n W
    ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y ≤ (max x y + M^2) • 1 := by
  intro S
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let U := max x y + M^2
  have hℓ := lt_min hx hy
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  have hSN : ‖S‖ ≤ M^2 := by
    calc
      ‖S‖ = ((Real.sqrt n)⁻¹ * ‖W‖)^2 := by
        rw [show S = (n : ℝ)⁻¹ • (Wᵀ * W) from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self,
          mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) hW 2
  have hxx : ‖S.toBlocks₁₁‖ ≤ M^2 :=
    (marginal_opNorm_le S ⟨Sum.inl, Sum.inl_injective⟩).trans hSN
  have hyy : ‖S.toBlocks₂₂‖ ≤ M^2 :=
    (marginal_opNorm_le S ⟨Sum.inr, Sum.inr_injective⟩).trans hSN
  have hB : B ≤ U • 1 := by
    have h := ridgeMatrix_uniform_bounds S.toBlocks₁₁ S.toBlocks₂₂
      (hS.submatrix Sum.inl) (hS.submatrix Sum.inr)
      hℓ hxx hyy x ⟨min_le_left _ _, le_max_left _ _⟩ y ⟨min_le_right _ _, le_max_right _ _⟩
    simpa only [B, U, add_comm (M^2) (max x y)] using h.2.1
  exact hB

/-- On a design with scaled operator norm at most M, all ordered noise roots lie at
least min(x,y)/(max(x,y)+M²) below one. The divisor n may differ from the row count. -/
theorem bulkExterior_one_of_design_bound (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M) :
    BulkExterior n x y 1 (min x y / (max x y + M^2)) W := by
  let S := bulkGram n W
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  let ℓ := min x y
  let U := max x y + M^2
  have hℓ : 0 < ℓ := lt_min hx hy
  have hU : 0 < U := add_pos_of_pos_of_nonneg (hx.trans_le (le_max_left _ _)) (sq_nonneg M)
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  have hB : B ≤ U • 1 := bulk_metric_upper_of_design_bound n W hx hy hW
  have hBC : ℓ • 1 ≤ B-C := by
    simpa only [bulkShiftedPencil, one_mul, one_smul] using
      bulkShiftedPencil_lower_bound n W (min_le_left x y) (min_le_right x y) (le_refl (1 : ℝ))
  obtain ⟨F, hroot, _⟩ := selectedRidgeBasis_spec S hS hx hy
  intro i
  let v := F.basis i
  have hv : v ⬝ᵥ (B *ᵥ v) = 1 := by simpa [v, B] using F.orth i i
  have he : C *ᵥ v = F.root i • (B *ᵥ v) := F.eigen i
  have hub := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg v
  have hlb := (Matrix.le_iff.mp hBC).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    he, dotProduct_smul, smul_eq_mul, hv, mul_one, sub_nonneg] at hub hlb
  have hq : 1/U ≤ v ⬝ᵥ v := (div_le_iff₀ hU).mpr (by linarith only [hub])
  have hs := (mul_le_mul_of_nonneg_left hq hℓ.le).trans hlb
  change selectedRidgeRoot x y i S + ℓ/U ≤ 1
  rw [← hroot i]
  linarith only [show ℓ/U ≤ 1-F.root i by simpa only [div_eq_mul_inv, one_mul] using hs]

end Papers.arxiv_2612_50207.SphericalDesign
