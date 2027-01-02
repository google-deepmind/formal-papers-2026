/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Known-mean and sample-centered covariance matrices, both with divisor n -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal centering matrix on the observations. -/
noncomputable def sampleCenter (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)

/-- The empirical covariance of residual rows, with divisor n. -/
noncomputable def empiricalGram (Z : Matrix (Fin n) ι ℝ) : Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • (Zᵀ * Z)

omit [Fintype ι] [DecidableEq ι] in
theorem empiricalGram_posSemidef (Z : Matrix (Fin n) ι ℝ) : (empiricalGram Z).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self Z
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (by positivity : 0 ≤ (n : ℝ)⁻¹)

omit [Fintype ι] [DecidableEq ι] in
/-- Selecting columns before forming the covariance gives its principal block. -/
theorem empiricalGram_select_columns {γ : Type*} (Z : Matrix (Fin n) ι ℝ) (f : γ → ι) :
    empiricalGram (Z.submatrix id f) = (empiricalGram Z).submatrix f f := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem sampleCenter_mul_apply (Z : Matrix (Fin n) ι ℝ) (i : Fin n) (j : ι) :
    (sampleCenter n * Z) i j = Z i j - (n : ℝ)⁻¹ * ∑ k, Z k j := by
  rw [sampleCenter, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simp [Matrix.mul_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Adding a common vector to all rows leaves their sample-centered values unchanged. -/
theorem sampleCenter_add_mean (hn : 0 < n) (Z : Matrix (Fin n) ι ℝ) (m : ι → ℝ) :
    sampleCenter n * (Matrix.of fun i j ↦ Z i j + m j) = sampleCenter n * Z := by
  ext i j
  simp only [sampleCenter_mul_apply, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem sampleCenter_opNorm_le_one (hn : 0 < n) : ‖sampleCenter n‖ ≤ 1 := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : J * J = (n : ℝ) • J := by ext; simp [J, Matrix.mul_apply]
  have hsym : (sampleCenter n)ᴴ = sampleCenter n := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [sampleCenter, Matrix.one_apply, eq_comm]
  have hH : sampleCenter n * sampleCenter n = sampleCenter n := by
    change (1 - (n : ℝ)⁻¹ • J) * (1 - (n : ℝ)⁻¹ • J) = 1 - (n : ℝ)⁻¹ • J
    have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hJ, smul_smul]
    simp [h]
  have h := l2_opNorm_conjTranspose_mul_self (sampleCenter n)
  rw [hsym, hH] at h
  by_contra! hgt
  nlinarith [mul_pos (sub_pos.mpr hgt) (zero_lt_one.trans hgt)]

theorem empiricalGram_opNorm (Z : Matrix (Fin n) ι ℝ) :
    ‖empiricalGram Z‖ = (n : ℝ)⁻¹ * ‖Z‖ ^ 2 := by
  have h := l2_opNorm_conjTranspose_mul_self Z
  rw [conjTranspose_eq_transpose_of_trivial] at h
  simp [empiricalGram, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), h, sq]

theorem centered_empiricalGram_opNorm_le (hn : 0 < n) (Z : Matrix (Fin n) ι ℝ) :
    ‖empiricalGram (sampleCenter n * Z)‖ ≤ ‖empiricalGram Z‖ := by
  have hZ := (l2_opNorm_mul (sampleCenter n) Z).trans
    (mul_le_mul_of_nonneg_right (sampleCenter_opNorm_le_one hn) (norm_nonneg Z))
  rw [one_mul] at hZ
  rw [empiricalGram_opNorm, empiricalGram_opNorm]
  gcongr

private theorem selectRows_opNorm_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] (A : Matrix α β ℝ) (f : γ ↪ α) : ‖A.submatrix f id‖ ≤ ‖A‖ := by
  classical
  rw [l2_opNorm_def (A.submatrix f id)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  refine le_trans ?_ (l2_opNorm_mulVec A x)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let g (j : α) := ((A *ᵥ x) j)^2
  change (∑ k, g (f k)) ≤ ∑ j, g j
  rw [← Finset.sum_image (f := g) (s := Finset.univ) f.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ sq_nonneg _)

private theorem transpose_norm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β ℝ) : ‖Bᵀ‖ = ‖B‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B

/-- A principal block of the joint covariance has no larger Euclidean operator norm. -/
theorem marginal_opNorm_le {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Matrix ι ι ℝ) (f : γ ↪ ι) : ‖A.submatrix f f‖ ≤ ‖A‖ := by
  have h := selectRows_opNorm_le ((A.submatrix f id)ᵀ) f
  change ‖(A.submatrix f f)ᵀ‖ ≤ ‖(A.submatrix f id)ᵀ‖ at h
  rw [transpose_norm, transpose_norm] at h
  exact h.trans (selectRows_opNorm_le A f)

end Papers.arxiv_2612_50207
