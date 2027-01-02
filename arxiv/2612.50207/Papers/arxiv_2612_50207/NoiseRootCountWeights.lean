/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventSpectralRepresentation
public import Papers.arxiv_2612_50207.EndpointNoiseMargin
import Mathlib.Tactic

/-! # Counting noise roots with the two marginal spectral weights -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "K" => Fin p ⊕ Fin q

/-- On a bounded design, each metric-normalized direction has at least the
displayed combined marginal weight, including a direction in a repeated eigenspace. -/
theorem bulkSpectralWeight_sum_lower (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M)
    (j : Fin (Fintype.card K)) :
    let v := selectedRidgeDirection x y j (bulkGram n W)
    1/(max x y + M^2)/n ≤ blockSpectralWeight n Sum.inl v + blockSpectralWeight n Sum.inr v := by
  let S := bulkGram n W
  let U := max x y + M^2
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  have hU : 0 < U := add_pos_of_pos_of_nonneg (hx.trans_le (le_max_left _ _)) (sq_nonneg M)
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  obtain ⟨F, _, hv⟩ := selectedRidgeBasis_spec S hS hx hy
  let v := F.basis j
  have hnorm : v ⬝ᵥ (B *ᵥ v) = 1 := by simpa [v, B] using F.orth j j
  have hB : B ≤ U • 1 := bulk_metric_upper_of_design_bound n W hx hy hW
  have hm := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm, sub_nonneg] at hm
  have hvv : 1/U ≤ v ⬝ᵥ v := (div_le_iff₀ hU).mpr (by linarith only [hm])
  have h := div_le_div_of_nonneg_right hvv (Nat.cast_nonneg n)
  change 1/U/n ≤ blockSpectralWeight n Sum.inl (selectedRidgeDirection x y j S) +
      blockSpectralWeight n Sum.inr (selectedRidgeDirection x y j S)
  rw [← hv j]
  simpa only [blockSpectralWeight, ← add_div, dotProduct, Fintype.sum_sum_type, sq, v] using h

/-- Above a fixed threshold e+η, each exceeding root contributes a definite amount
to the sum of the two weighted positive parts. The count includes multiplicities. -/
theorem noiseRootCount_le_weighted_excess (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M)
    (e : ℝ) {η : ℝ} (hη : 0 < η) :
    let d := fun j ↦ selectedRidgeRoot x y j (bulkGram n W)
    let v := fun j ↦ selectedRidgeDirection x y j (bulkGram n W)
    (η/(max x y+M^2)) * (((Finset.univ.filter fun j ↦ e+η < d j).card : ℝ)/n) ≤
      ∑ j, (blockSpectralWeight n Sum.inl (v j) + blockSpectralWeight n Sum.inr (v j)) *
        max (d j-e) 0 := by
  classical
  intro d v
  let U := max x y + M^2
  let A := Finset.univ.filter fun j ↦ e+η < d j
  let w := fun j ↦ blockSpectralWeight n Sum.inl (v j) + blockSpectralWeight n Sum.inr (v j)
  have hw j : 0 ≤ w j := add_nonneg (blockSpectralWeight_nonneg ..) (blockSpectralWeight_nonneg ..)
  calc
    η/U * ((A.card : ℝ)/n) = ∑ _j ∈ A, (1/U/n)*η := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ A, w j * max (d j-e) 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have hd := (Finset.mem_filter.mp hj).2
      apply mul_le_mul (bulkSpectralWeight_sum_lower n W hx hy hW j) _ hη.le (hw j)
      exact (show η ≤ d j-e by linarith only [hd]).trans (le_max_left _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun j _ _ ↦ mul_nonneg (hw j) (le_max_right _ _))

end Papers.arxiv_2612_50207.SphericalDesign
