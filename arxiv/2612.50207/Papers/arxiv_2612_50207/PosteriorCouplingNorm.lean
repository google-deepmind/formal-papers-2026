/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSchurSeparation
public import Papers.arxiv_2612_50207.PencilPenaltyBounds
public import Papers.arxiv_2612_50207.SampleCentering
import Mathlib.Tactic

/-! # Operator norm of the posterior signal-to-bulk block -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem restrict_rows {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (f : ν ↪ ι) :
    ‖A.submatrix f id‖ ≤ ‖A‖ := by
  classical
  rw [l2_opNorm_def (A.submatrix f id)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  refine le_trans ?_ (l2_opNorm_mulVec A x)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let g (i : ι) := ((A *ᵥ x) i)^2
  change (∑ k, g (f k)) ≤ ∑ i, g i
  rw [← Finset.sum_image (f := g) (s := Finset.univ) f.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ sq_nonneg _)

private theorem rect_norm_le {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (A : Matrix ι ι ℝ) (f : μ ↪ ι) (g : ν ↪ ι) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  have h := restrict_rows ((A.submatrix f id)ᵀ) g
  change ‖(A.submatrix f g)ᵀ‖ ≤ ‖(A.submatrix f id)ᵀ‖ at h
  simp only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] at h
  exact h.trans (restrict_rows A f)

variable {n p q : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "M" => Matrix I I ℝ

/-- Compressing the posterior to the signal rows and bulk columns in an orthogonal
frame gives a dimension-independent bound in terms of the aspect ratios and Gram norm. -/
theorem posterior_coupling_norm_le (T : Matrix (Fin n) I ℝ) (U : M) (hU : Uᵀ*U = 1)
    {ρ D H : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hx : ((p+1 : ℕ) : ℝ)/n ≤ D)
    (hy : ((q+1 : ℕ) : ℝ)/n ≤ D) (hs : ‖empiricalGram T‖ ≤ H) :
    ‖(sphericalPosteriorSignalBlocks n p q ρ (fun i ↦ WithLp.toLp 2 (T i)) U).toBlocks₁₂‖ ≤
      D + (1-ρ^2)⁻¹ * (2*ρ^2+ρ) * H := by
  let gx := ((p+1 : ℕ) : ℝ)/n
  let gy := ((q+1 : ℕ) : ℝ)/n
  let S := empiricalGram T
  let X := ridgeCrossMatrix S
  let K := posteriorOracleMatrix S gx gy ρ
  let d : I → ℝ := Sum.elim (fun _ ↦ gx) (fun _ ↦ gy)
  have hden : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hdiag : ‖diagonal d‖ ≤ D := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ((by positivity : 0 ≤ gx).trans hx)]
    rintro (i|j)
    · simpa only [d, Sum.elim_inl, Real.norm_of_nonneg (by positivity : 0 ≤ gx)] using hx
    · simpa only [d, Sum.elim_inr, Real.norm_of_nonneg (by positivity : 0 ≤ gy)] using hy
  have heq : K = diagonal d - (1-ρ^2)⁻¹ • ((-(ρ^2)) • (S-X) + ρ • X) := by
    ext (i|i) (j|j) <;>
      simp [K,posteriorOracleMatrix,d,X,ridgeCrossMatrix,Matrix.diagonal_apply,
        smul_eq_mul,toBlocks₁₁,toBlocks₂₂,toBlocks₁₂,toBlocks₂₁]
  have hX : ‖X‖ ≤ H := (ridgeCrossMatrix_opNorm_le S).trans hs
  have hD : ‖S-X‖ ≤ H+H := (norm_sub_le _ _).trans (add_le_add hs hX)
  have hK : ‖K‖ ≤ D + (1-ρ^2)⁻¹ * (2*ρ^2+ρ) * H := by
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add hdiag ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
    have hz := norm_add_le ((-(ρ^2)) • (S-X)) (ρ • X)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hρ.le] at hz
    have h := hz.trans (add_le_add (mul_le_mul_of_nonneg_left hD (sq_nonneg ρ))
      (mul_le_mul_of_nonneg_left hX hρ.le))
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hden.le)).trans_eq (by ring)
  have hU₂ := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial, hU, norm_one] at hU₂
  have hUt : ‖Uᵀ‖ = ‖U‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose U
  have hrot : ‖Uᵀ*K*U‖ ≤ ‖K‖ := by
    calc
      _ ≤ ‖Uᵀ*K‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ (‖Uᵀ‖*‖K‖)*‖U‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖K‖ := by rw [hUt]; linear_combination -‖K‖ * hU₂
  let e := (order p q).toEmbedding
  let f : Fin 2 ↪ I := Function.Embedding.inl.trans e
  let g : Fin p ⊕ Fin q ↪ I := Function.Embedding.inr.trans e
  exact (rect_norm_le (Uᵀ*K*U) f g).trans (hrot.trans hK)

end Papers.arxiv_2612_50207.SphericalDesign
