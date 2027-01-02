/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventSpectralRepresentation
import Mathlib.Tactic

/-! # Total variation of the effective trace weights -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder

variable {p q r : ℕ}
local notation "K" => Fin p ⊕ Fin q
local notation "Obs" => Fin r ⊕ Fin r

/-- The ridge normalization matrix is the score Gram matrix plus the penalty. -/
theorem viewDesign_metric_decomposition (n : ℕ) (W : Matrix (Fin r) K ℝ) (x y : ℝ) :
    let S := bulkGram n W
    let V := viewDesign n W
    ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y = penalty p q x y + Vᵀ * V := by
  intro S V
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  have h₁ : B - C = penalty p q x y + Vᵀ * observationForm r 1 * V := by
    simpa only [B, C, S, V, bulkGram, one_smul] using pencil_design n W x y 1
  have h₀ : -C = Vᵀ * observationForm r 0 * V := by
    simpa only [C, S, V, bulkGram, zero_smul, zero_sub, zero_add] using pencil_design n W x y 0
  have he : observationForm r 1 - observationForm r 0 = (1 : Matrix Obs Obs ℝ) := by
    ext (i|i) (j|j) <;> simp [observationForm, Matrix.one_apply]
  calc
    B = (B - C) - (-C) := by abel
    _ = penalty p q x y + Vᵀ * (observationForm r 1 - observationForm r 0) * V := by
      rw [h₁, h₀, Matrix.mul_sub, Matrix.sub_mul]; abel
    _ = _ := by rw [he, Matrix.mul_one]

/-- A metric-normalized direction has at most unit squared score norm. -/
theorem selected_score_energy_le_one (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin (Fintype.card K)) :
    let z := viewDesign n W *ᵥ selectedRidgeDirection x y k (bulkGram n W)
    z ⬝ᵥ z ≤ 1 := by
  let S := bulkGram n W
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  obtain ⟨F, _, hv⟩ := selectedRidgeBasis_spec S hS hx hy
  let v := F.basis k
  have hp : 0 ≤ penalty p q x y := by
    simpa [ridgeMatrix, penalty, frame] using
      (ridgeMatrix_lower_bound (0 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin q) ℝ)
        PosSemidef.zero PosSemidef.zero hx.le hy.le)
  have hpos := (Matrix.le_iff.mp hp).dotProduct_mulVec_nonneg v
  have hn : v ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ v) = 1 := by
    simpa [v] using F.orth k k
  rw [viewDesign_metric_decomposition n W x y] at hn
  simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_transpose_mulVec] at hn
  simp only [star_trivial, sub_zero] at hpos
  change (viewDesign n W *ᵥ selectedRidgeDirection x y k S) ⬝ᵥ
    (viewDesign n W *ᵥ selectedRidgeDirection x y k S) ≤ 1
  rw [← hv k]
  change (viewDesign n W *ᵥ v) ⬝ᵥ (viewDesign n W *ᵥ v) ≤ 1
  linarith only [hn, hpos]

private theorem projected_score_energy (z : Obs → ℝ) (i : Fin 2) :
    let u := sphericalSignalMap (Fin r) 0 i *ᵥ z
    u ⬝ᵥ u ≤ z ⬝ᵥ z := by
  have h (f : Fin r → ℝ) : 0 ≤ f ⬝ᵥ f :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (f j)
  fin_cases i <;>
    simp [sphericalSignalMap, fromCols_mulVec, dotProduct, Fintype.sum_sum_type,
      Function.comp_def] <;> exact h _

/-- The absolute mass of each of the four signed score measures is bounded by
the total number of feature coordinates divided by the original sample size. -/
theorem effective_score_weight_total_variation (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : Fin 2) :
    let z := fun k ↦ viewDesign n W *ᵥ selectedRidgeDirection x y k (bulkGram n W)
    let s := fun i k ↦ sphericalSignalMap (Fin r) 0 i *ᵥ z k
    (∑ k, |(s a k ⬝ᵥ s b k) / (n : ℝ)|) ≤ ((p:ℝ) + q) / n := by
  intro z s
  have hc (k) : |s a k ⬝ᵥ s b k| ≤ 1 := by
    have ha := (projected_score_energy (z k) a).trans (selected_score_energy_le_one n W hx hy k)
    have hb := (projected_score_energy (z k) b).trans (selected_score_energy_le_one n W hx hy k)
    have hsum : (∑ j, |s a k j * s b k j|) ≤
        ∑ j, (s a k j * s a k j + s b k j * s b k j) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      nlinarith [sq_nonneg (|s a k j| - |s b k j|), sq_abs (s a k j), sq_abs (s b k j)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    change s a k ⬝ᵥ s a k ≤ 1 at ha
    change s b k ⬝ᵥ s b k ≤ 1 at hb
    unfold dotProduct at ha hb
    linarith
  calc
    _ ≤ ∑ _ : Fin (Fintype.card K), (1:ℝ)/n := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      exact div_le_div_of_nonneg_right (hc k) (Nat.cast_nonneg n)
    _ = _ := by simp [div_eq_mul_inv]

end Papers.arxiv_2612_50207.SphericalDesign
