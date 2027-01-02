/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedInverseEmbedding
public import Papers.arxiv_2612_50207.DeletedInverseRank
public import Papers.arxiv_2612_50207.DeletedInverseWitness
public import Papers.arxiv_2612_50207.DeletedInverseBulkLimits
import Mathlib.Tactic

/-! # Marginal traces of a full inverse witness and the Gaussian posterior bulk inverse -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "J" => Fin p ⊕ Fin q
local notation "Mat" => Matrix I I ℝ

private theorem rotate_norm (U G : Mat) (hU : Uᵀ*U=1) : ‖Uᵀ*G*U‖ ≤ ‖G‖ := by
  have hu := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial, hU, norm_one] at hu
  have hut : ‖Uᵀ‖ = ‖U‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose U
  calc
    _ ≤ ‖Uᵀ*G‖ * ‖U‖ := l2_opNorm_mul _ _
    _ ≤ (‖Uᵀ‖ * ‖G‖)*‖U‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖G‖ := by rw [hut]; linear_combination -‖G‖ * hu

/-- For any bounded full inverse witness, each normalized marginal trace differs from
the corresponding posterior bulk inverse trace by at most a dimension-free constant over n. -/
theorem deletedInverse_geometry (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q)
    (X : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (Y : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hX : Xᵀ*X=1) (hY : Yᵀ*Y=1) (G : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ)
    (w : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) {C b : ℝ} (hG : ‖G‖ ≤ C)
    (hGK : G * posteriorTraceDataMatrix n p q ρ d = 1 - vecMulVec w.ofLp w.ofLp)
    (hb : 0 < b) (hf : b • 1 ≤ (sphericalPosteriorSignalBlocks n p q ρ d (frame X Y)).toBlocks₂₂) :
    dist (posteriorMarginalTracePair n G)
        (posteriorBulkTracePair n (sphericalPosteriorSignalBlocks n p q ρ d (frame X Y)).toBlocks₂₂) ≤
      (6*(C+b⁻¹))/(n:ℝ) := by
  let U := frame X Y
  let K := posteriorTraceDataMatrix n p q ρ d
  let e := order p q
  let K' := Uᵀ*K*U
  let G' := Uᵀ*G*U
  let A := K'.submatrix e e
  let B := A.toBlocks₂₂
  let E : Matrix (Fin 2 ⊕ (Fin p ⊕ Fin q)) (Fin 2 ⊕ (Fin p ⊕ Fin q)) ℝ := fromBlocks 0 0 0 B⁻¹
  let D := deletedInverseUnorder B⁻¹
  have hU : Uᵀ*U=1 := by simp [U,frame,fromBlocks_transpose,fromBlocks_multiply,hX,hY]
  have hUt := mul_eq_one_comm.mp hU
  have hrot : G'*K' = 1-unitVectorProjector (Uᵀ *ᵥ w.ofLp) := by
    calc
      _ = Uᵀ*(G*K)*U := by
        change Uᵀ*G*U*(Uᵀ*K*U) = _
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᵀ, hUt, one_mul]
      _ = _ := by
        rw [show G*K = _ from hGK, Matrix.mul_sub, Matrix.sub_mul, mul_one,hU]
        congr 1
        rw [mul_vecMulVec,vecMulVec_mul, ← mulVec_transpose]
        rfl
  obtain ⟨hpos, hinv⟩ := posDef_and_inverse_norm_of_lower_bound B hb hf
  have hdef : (1-K'*D).rank ≤ 2 := by
    have hA : A.submatrix e.symm e.symm = K' := by simp [A,submatrix_submatrix]
    have heq : 1-K'*D = (1-A*E).submatrix e.symm e.symm := by
      rw [← hA]
      change 1-A.submatrix e.symm e.symm * E.submatrix e.symm e.symm = _
      rw [submatrix_mul_equiv]
      change _ = (1 : Matrix (Fin 2 ⊕ (Fin p ⊕ Fin q)) (Fin 2 ⊕ (Fin p ⊕ Fin q)) ℝ).submatrix
        e.symm e.symm - (A*E).submatrix e.symm e.symm
      rw [submatrix_one_equiv]
    rw [heq]
    change ((1-A*E).reindex e e).rank ≤ 2
    rw [rank_reindex]
    exact deletedInverse_signal_defect_rank A (B.isUnit_iff_isUnit_det.mp hpos.isUnit)
  have hD : ‖D‖ ≤ b⁻¹ := (deletedInverse_reindex_norm_le e.symm E).trans
    ((deletedInverseEmbedded_norm_le B⁻¹).trans (by simpa only [one_div] using hinv))
  let dx : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ := diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  let dy : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ := diagonal (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  have opx : ‖dx‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro (i|j) <;> simp
  have opy : ‖dy‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro (i|j) <;> simp
  have trX (Z : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) :
      (dx*Z).trace = Z.toBlocks₁₁.trace := by
    simp [dx, trace, diag, diagonal_mul, Fintype.sum_sum_type,toBlocks₁₁]
  have trY (Z : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) :
      (dy*Z).trace = Z.toBlocks₂₂.trace := by
    simp [dy, trace, diag, diagonal_mul, Fintype.sum_sum_type,toBlocks₂₂]
  have he (P : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (hp : ‖P‖ ≤ 1) :
      |(P*G').trace / n - (P*D).trace / n| ≤ (6*(C+b⁻¹))/(n:ℝ) := by
    rw [← sub_div, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have h := deletedInverse_trace_sub_le P G' K' D _ 2 hrot hdef hp
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,show (2:ℝ)*3=6 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add ((rotate_norm U G hU).trans hG) hD) (by norm_num))
  have hx := he dx opx
  have hy := he dy opy
  obtain ⟨gx,gy⟩ := deletedInverse_frame_traces X Y hX hY G
  obtain ⟨bx,by'⟩ := deletedInverseUnorder_traces B⁻¹
  change G'.toBlocks₁₁.trace = _ at gx
  change G'.toBlocks₂₂.trace = _ at gy
  rw [trX,trX,gx,show D.toBlocks₁₁.trace = _ from bx] at hx
  rw [trY,trY,gy,show D.toBlocks₂₂.trace = _ from by'] at hy
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨hx,hy⟩

end Papers.arxiv_2612_50207.SphericalDesign
