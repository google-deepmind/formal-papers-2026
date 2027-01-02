/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignalColumnPencil
public import Papers.arxiv_2612_50207.ComplexRestorationTrace
import Mathlib.Tactic

/-! # The real part of the covariance-weighted complex trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

private theorem mode_projected_trace (S : Matrix I I ℝ) (hS : S.IsHermitian) (w : I → ℝ)
    (i j : Fin 2) :
    (viewProjection i * vecMulVec w w * viewProjection j * S).trace = edgeModeWeight S w i j := by
  have h := projected_trace_entry 1 (vecMulVec w w) S i j
  simp only [Nat.cast_one, inv_one, one_mul] at h
  rw [← h]
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have diagX : (vecMulVec w w).toBlocks₁₁ = vecMulVec a a := rfl
  have diagY : (vecMulVec w w).toBlocks₂₂ = vecMulVec b b := rfl
  have xy : (vecMulVec w w).toBlocks₁₂ = vecMulVec a b := rfl
  have yx : (vecMulVec w w).toBlocks₂₁ = vecMulVec b a := rfl
  have hxy : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext l k
    exact (hS.apply (.inr l) (.inl k)).symm
  have tr {d k : Type} [Fintype d] [Fintype k] (A : Matrix k d ℝ) (u : d → ℝ) (v : k → ℝ) :
      (vecMulVec u v * A).trace = v ⬝ᵥ (A *ᵥ u) := by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  rw [edgeModeWeight_eq_blocks hS]
  fin_cases i <;> fin_cases j <;>
    simp [normalizedTraceMatrix, diagX, diagY, xy, yx, tr, hxy, dotProduct_transpose_mulVec, a, b]

/-- Taking real parts of the four normalized traces gives the full signed spectral sum
at any real level. Every eigenvector in a tied eigenspace appears with its common weight. -/
theorem complexNormalizedTraceMatrix_resolvent_re (n : ℕ) (S : Matrix I I ℝ)
    (hS : S.PosSemidef) {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (t : ℝ) :
    (complexNormalizedTraceMatrix n (complexRidgePencil S x y (t + η * Complex.I))⁻¹
      (S.map Complex.ofReal)).map Complex.re = smoothedRidgeTrace n S x y η t := by
  obtain ⟨F,hd,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  let z : ℂ := t + η * Complex.I
  let V := fun k ↦ vecMulVec (F.basis k) (F.basis k)
  let φ := Complex.ofRealHom.mapMatrix (m := I)
  have hz : z.im ≠ 0 := by simpa [z] using hη.ne'
  have weight (d : ℝ) : (((d:ℂ)-z)⁻¹).re = -smoothedInverseWeight η (t-d) := by
    simp [Complex.inv_re, Complex.normSq_apply, z, smoothedInverseWeight, sq]
    ring_nf
  ext i j
  have hmode (k) : ((complexViewProjection i * φ (V k) * complexViewProjection j * φ S).trace) =
      ((edgeModeWeight S (F.basis k) i j : ℝ) : ℂ) := by
    change (φ (viewProjection i) * φ (V k) * φ (viewProjection j) * φ S).trace = _
    rw [← map_mul, ← map_mul, ← map_mul]
    change ((_ : Matrix I I ℝ).map Complex.ofReal).trace = _
    exact (AddMonoidHom.map_trace Complex.ofRealHom
      (viewProjection i * V k * viewProjection j * S)).symm.trans
      (congrArg Complex.ofReal (mode_projected_trace S hS.isHermitian (F.basis k) i j))
  have hc := F.complex_shifted_inverse_eq_sum z hz
  change (complexNormalizedTraceMatrix n (complexRidgePencil S x y z)⁻¹ (φ S) i j).re = _
  rw [show (complexRidgePencil S x y z)⁻¹ =
      ∑ k, ((F.root k:ℂ)-z)⁻¹ • φ (V k) from hc]
  simp only [complexNormalizedTraceMatrix, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, hmode, Finset.mul_sum, Complex.re_sum,
    smoothedRidgeTrace, ridgeMatrixTraceTest, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [← hd, ← hw]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re, weight]

/-- At the fitted leading root the full spectral sum is exactly the trace matrix
used by the estimator. The zero weight on a tied leading mode makes this identity
independent of the size of the leading gap. -/
theorem smoothedRidgeTraceMatrix_eq_at_leadingRoot (n : ℕ) (S : Matrix I I ℝ)
    (hS : S.IsHermitian) (dim : 2 ≤ Fintype.card I) (x y η : ℝ) :
    smoothedRidgeTraceMatrix n S dim x y η =
      smoothedRidgeTrace n S x y η (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S) := by
  let w := fun j ↦ selectedRidgeDirection x y j S
  let d := fun j ↦ selectedRidgeRoot x y j S
  let t := d ((0 : Fin 2).castLE dim)
  let a := fun j ↦ smoothedInverseWeight η (d j-t)
  have hR : smoothedReducedRidgeInverse dim x y η S = ∑ j, a j • vecMulVec (w j) (w j) := by
    ext k l
    rw [smoothedReducedRidgeInverse_entry]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, a, d, t, w,
      mul_assoc]
  have odd (u v : ℝ) : smoothedInverseWeight η (u-v) = -smoothedInverseWeight η (v-u) := by
    unfold smoothedInverseWeight
    rw [show u-v = -(v-u) by ring, neg_sq, neg_div]
  ext i j
  rw [smoothedRidgeTraceMatrix, projected_trace_entry, hR]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
    trace_smul, smul_eq_mul, mode_projected_trace S hS, smoothedRidgeTrace, ridgeMatrixTraceTest,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply]
  have ha j : a j = -smoothedInverseWeight η (t-d j) := odd _ _
  simp only [ha, neg_mul, Finset.sum_neg_distrib, mul_neg, w, t, d]

end Papers.arxiv_2612_50207
