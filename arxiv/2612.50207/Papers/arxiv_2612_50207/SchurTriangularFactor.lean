/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootCount
public import Papers.arxiv_2612_50207.RidgeMatrixBounds
public import Papers.arxiv_2612_50207.DeterministicBlockNorm
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! # The triangular factor for the two signal coordinates in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Full" => Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ

private theorem norm_pad_signal_le (X : Two) :
    ‖(fromBlocks X 0 0 0 : Full)‖ ≤ ‖X‖ := by
  let U : Matrix (Fin 2 ⊕ ι) (Fin 2) ℝ := fromRows 1 0
  have hU : Uᵀ * U = 1 := by simp [U, transpose_fromRows, fromCols_mul_fromRows]
  have hN := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial, hU, norm_one] at hN
  have hu : ‖U‖ = 1 := by nlinarith [norm_nonneg U]
  have ht : ‖Uᵀ‖ = 1 := (show ‖Uᵀ‖ = ‖U‖ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose U).trans hu
  have he : U * X * Uᵀ = (fromBlocks X 0 0 0 : Full) := by
    simp [U, transpose_fromRows, fromRows_mul]
    ext (i|i) (j|j) <;> rfl
  rw [← he]
  calc
    _ ≤ ‖U * X‖ * ‖Uᵀ‖ := l2_opNorm_mul _ _
    _ ≤ ‖X‖ := by simpa [hu, ht] using l2_opNorm_mul U X

private theorem norm_pad_cross (Z : Matrix (Fin 2) ι ℝ) :
    ‖(fromBlocks 0 Z 0 0 : Full)‖ = ‖Z‖ := by
  let W : Full := fromBlocks 0 Z 0 0
  have h₁ := l2_opNorm_conjTranspose_mul_self W
  have h₂ := l2_opNorm_conjTranspose_mul_self Z
  simp only [conjTranspose_eq_transpose_of_trivial] at h₁ h₂
  have he : Wᵀ * W = fromBlocks 0 0 0 (Zᵀ * Z) := by
    simp [W, fromBlocks_transpose, fromBlocks_multiply]
  rw [he, SphericalDesign.norm_featurePadding, h₂] at h₁
  change ‖W‖ = ‖Z‖
  nlinarith [norm_nonneg W, norm_nonneg Z]

/-- The unit upper triangular factor in the Schur complement factorization. -/
noncomputable def signalSchurFactor (K : Full) : Full :=
  fromBlocks 1 (K.toBlocks₁₂ * K.toBlocks₂₂⁻¹) 0 1

/-- A bulk lower bound and a bound on the coupling control the inverse triangular
factor. Replacing the signal Schur block by any matrix M incurs at most its own
operator norm error, since the first two columns of the triangular factor are fixed. -/
theorem signalSchurFactor_comparison (K : Full) (hK : K.IsHermitian) (M : Two)
    {b C : ℝ} (hb : 0 < b) (hB : b • 1 ≤ K.toBlocks₂₂) (hC : ‖K.toBlocks₁₂‖ ≤ C) :
    IsUnit (signalSchurFactor K) ∧ ‖(signalSchurFactor K)⁻¹‖ ≤ 1 + C / b ∧
    ‖K - signalSchurFactor K * fromBlocks M 0 0 K.toBlocks₂₂ * (signalSchurFactor K)ᵀ‖ ≤
      ‖signalSchurComplement K - M‖ := by
  let B := K.toBlocks₂₂
  let V := K.toBlocks₁₂
  let Z := V * B⁻¹
  let L := signalSchurFactor K
  let J : Full := fromBlocks 1 (-Z) 0 1
  have hJL : J * L = 1 := by
    simp [J, L, Z, V, B, signalSchurFactor, fromBlocks_multiply]
  obtain ⟨hpos, hinv⟩ := posDef_and_inverse_norm_of_lower_bound B hb hB
  have hz : ‖Z‖ ≤ C / b := calc
    _ ≤ ‖V‖ * ‖B⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ C * (1 / b) := mul_le_mul hC hinv (norm_nonneg _) ((norm_nonneg V).trans hC)
    _ = C / b := by ring
  let := invertibleOfLeftInverse L J hJL
  refine ⟨isUnit_of_invertible L, ?_, ?_⟩
  · change ‖L⁻¹‖ ≤ _
    rw [Matrix.inv_eq_left_inv hJL]
    have he : J = 1 + (fromBlocks 0 (-Z) 0 0 : Full) := by
      rw [← fromBlocks_one (l := Fin 2) (m := ι), fromBlocks_add]
      simp [J]
    rw [he]
    exact (norm_add_le _ _).trans (by simpa [norm_pad_cross] using add_le_add_left hz 1)
  · have hBt : B⁻¹ᵀ = B⁻¹ := by
      simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian.inv
    have hVt : Vᵀ = K.toBlocks₂₁ := by
      have ht : Kᵀ = K := by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hK
      exact congrArg Matrix.toBlocks₂₁ ht
    have hbmul : B⁻¹ * B = 1 := nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hpos.isUnit)
    have hzb : Z * B = V := by simp only [Z, Matrix.mul_assoc, hbmul, Matrix.mul_one]
    have hztr : B * Zᵀ = K.toBlocks₂₁ := by
      simpa only [transpose_mul, show Bᵀ = B by
        simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian,
        hVt] using congrArg Matrix.transpose hzb
    have hprod (T : Two) : L * fromBlocks T 0 0 B * Lᵀ =
        fromBlocks (T + V * Zᵀ) V K.toBlocks₂₁ B := by
      change fromBlocks 1 Z 0 1 * fromBlocks T 0 0 B * (fromBlocks 1 Z 0 1 : Full)ᵀ = _
      simp [fromBlocks_transpose, fromBlocks_multiply, hzb, hztr]
    have hcross : V * Zᵀ = V * B⁻¹ * K.toBlocks₂₁ := by
      simp only [Z, transpose_mul, hBt, hVt, Matrix.mul_assoc]
    have hs : signalSchurComplement K = K.toBlocks₁₁ - V * B⁻¹ * K.toBlocks₂₁ := by
      let f (d : DecidableEq ι) : Two :=
        letI := d
        K.toBlocks₁₁ - V * B⁻¹ * K.toBlocks₂₁
      exact congrArg f (Subsingleton.elim (Classical.decEq ι) (inferInstance : DecidableEq ι))
    have he : K - L * fromBlocks M 0 0 B * Lᵀ =
        fromBlocks (signalSchurComplement K - M) 0 0 0 := by
      rw [hprod, hcross, hs]
      ext (i|i) (j|j)
      · change K.toBlocks₁₁ i j - (M i j + (V * B⁻¹ * K.toBlocks₂₁) i j) =
            (K.toBlocks₁₁ i j - (V * B⁻¹ * K.toBlocks₂₁) i j) - M i j
        ring
      all_goals exact sub_self _
    rw [show K - signalSchurFactor K * fromBlocks M 0 0 K.toBlocks₂₂ *
        (signalSchurFactor K)ᵀ = _ from he]
    exact norm_pad_signal_le _

end Papers.arxiv_2612_50207
