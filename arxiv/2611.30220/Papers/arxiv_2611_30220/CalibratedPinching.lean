/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedCurve
public import Papers.arxiv_2611_30220.MeasurementGram

/-!
# The pinching argument with a fixed ancilla

The ancillary square root preserves the rectangular Gram identity, even at a
singular density. For a pure Gram component the resulting pinching gap is exactly
the calibrated subentropy of its label distribution.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set Representations ClassicalCurve Measurement Pinching Quadratic
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {X B C D : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The subentropy increase from pinching the label register in the product with ν. -/
@[expose] def calibratedGap (ν : Matrix C C ℂ) (G : Matrix (X × B) (X × B) ℂ) : ℝ :=
  matrixSubentropy (blockPinch G ⊗ₖ ν) - matrixSubentropy (G ⊗ₖ ν)

/-- Tensoring a Gram factor with the ancillary square root converts both rectangular
Gram products at once, including for an ancillary density with a kernel. -/
theorem calibrated_rectangular_gram {C I J : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (V : Matrix I J ℂ) :
    matrixSubentropy ((V.conjTranspose * V) ⊗ₖ ν) =
      matrixSubentropy ((V * V.conjTranspose) ⊗ₖ ν) := by
  let S := CFC.sqrt ν
  have hh : S.conjTranspose = S := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hs : S * S = ν := CFC.sqrt_mul_sqrt_self _ hν.nonneg
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hh, hs] using
    matrixSubentropy_rectangular_gram (V ⊗ₖ S)

theorem pure_tensor_subentropy (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (v : D → ℂ)
    (hv : amplitude v v = 1) :
    matrixSubentropy (projector v ⊗ₖ ν) = matrixSubentropy ν := by
  let V : Matrix D Unit ℂ := fun d _ ↦ v d
  have hl : V.conjTranspose * V = 1 := by
    ext i j
    change (∑ k, star (v k) * v k) = (1 : Matrix Unit Unit ℂ) i j
    simpa [amplitude, dotProduct] using hv
  have hr : V * V.conjTranspose = projector v := by
    ext i j
    change (∑ _ : Unit, v i * star (v j)) = v i * star (v j)
    simp
  let e := Equiv.uniqueProd C Unit
  have he : (1 : Matrix Unit Unit ℂ) ⊗ₖ ν = ν.submatrix e e := by
    ext ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
    change (1 : Matrix Unit Unit ℂ) () () * ν i j = ν i j
    simp
  rw [← hr, ← calibrated_rectangular_gram ν hν V, hl, he, reindex_subentropy]

/-- On a pure Gram component the conditional increase equals the calibrated subentropy
of its label masses. The ancillary state may have any rank, and block masses may vanish. -/
theorem calibrated_gap_projector (ν : Matrix C C ℂ) (hν : ν.PosSemidef)
    (v : X × B → ℂ) (hv : amplitude v v = 1) :
    calibratedGap ν (projector v) = calibratedSubentropy ν (labelMass (projector v)) := by
  let W : Matrix (X × B) X ℂ := fun i x ↦ if i.1 = x then v i else 0
  have hm (x : X) : labelMass (projector v) x = ∑ b, Complex.normSq (v (x,b)) := by
    simp only [labelMass, projector, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  have hl : W.conjTranspose * W = diagonal (fun x ↦ (labelMass (projector v) x : ℂ)) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases h : x = y
    · subst y
      rw [diagonal_apply_eq, hm]
      simp [W, Fintype.sum_prod_type, Complex.normSq_eq_conj_mul_self]
    · simp [W, Fintype.sum_prod_type, h, eq_comm]
  have hr : W * W.conjTranspose = blockPinch (projector v) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases h : i.1 = j.1
    · simp [W, blockPinch, projector, h, vecMulVec, Pi.star_apply]
    · simp [W, blockPinch, h, eq_comm]
  rw [calibratedGap, calibratedSubentropy, pure_tensor_subentropy ν hν v hv, ← hr,
    ← calibrated_rectangular_gram ν hν W, hl]

/-- Tensoring with a fixed density is affine and leaves the label register unchanged.
Thus pinching the enlarged matrix gives a nonnegative gain convex in the original matrix. -/
theorem calibrated_gap_laws (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htr : ν.trace = 1)
    (i₀ : X × (B × C)) :
    ConvexOn ℝ {G : Matrix (X × B) (X × B) ℂ | G.PosSemidef ∧ G.trace = 1} (calibratedGap ν) ∧
    ∀ G : Matrix (X × B) (X × B) ℂ, G.PosSemidef → G.trace = 1 → 0 ≤ calibratedGap ν G := by
  let e := (Equiv.prodAssoc X B C).symm
  let extend (G : Matrix (X × B) (X × B) ℂ) := (G ⊗ₖ ν).submatrix e e
  let gain (H : Matrix (X × (B × C)) (X × (B × C)) ℂ) :=
    matrixSubentropy (blockPinch H) - matrixSubentropy H
  have hstate (G : Matrix (X × B) (X × B) ℂ) (hG : G.PosSemidef) (ht : G.trace = 1) :
      (extend G).PosSemidef ∧ (extend G).trace = 1 := by
    refine ⟨(hG.kronecker hν).submatrix e, ?_⟩
    rw [show (extend G).trace = (G ⊗ₖ ν).trace from
      e.sum_comp (fun i ↦ (G ⊗ₖ ν) i i), Matrix.trace_kronecker, ht, one_mul]
    exact htr
  have hgain (G : Matrix (X × B) (X × B) ℂ) : gain (extend G) = calibratedGap ν G := by
    have hpinch : blockPinch (extend G) = extend (blockPinch G) := by
      ext ⟨x,b,c⟩ ⟨y,d,f⟩
      change (if x = y then G (x,b) (y,d) * ν c f else 0) =
        (if x = y then G (x,b) (y,d) else 0) * ν c f
      by_cases h : x = y <;> simp [h]
    simp only [gain, hpinch, extend, reindex_subentropy, calibratedGap]
  constructor
  · refine ⟨(actual_pinching_gap_laws (i₀.1, i₀.2.1)).1.1, ?_⟩
    intro A hA B' hB a b ha hb hab
    have h := (actual_pinching_gap_laws i₀).1.2 (hstate A hA.1 hA.2) (hstate B' hB.1 hB.2)
      ha hb hab
    change gain (a • extend A + b • extend B') ≤ a • gain (extend A) + b • gain (extend B') at h
    have hlin : extend (a • A + b • B') = a • extend A + b • extend B' := by
      simp only [extend, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.submatrix_add,
        Matrix.submatrix_smul]
      rfl
    simpa only [← hlin, hgain] using h
  · intro G hG ht
    rw [← hgain]
    exact (actual_pinching_gap_laws i₀).2 _ (hstate G hG ht).1 (hstate G hG ht).2

/-- The extended conditional subentropy equals the calibrated Gram gap. -/
theorem conditional_product_eq_calibratedGap (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (ν : Matrix C C ℂ) (hν : ν.PosSemidef) :
    conditionalQ (fun x ↦ A x ⊗ₖ ν) =
      calibratedGap ν ((rowRoot A).conjTranspose * rowRoot A) := by
  let e := (Equiv.prodAssoc X B C).symm
  have hj : jointState (fun x ↦ A x ⊗ₖ ν) = (jointState A ⊗ₖ ν).submatrix e e := by
    ext ⟨x,b,c⟩ ⟨y,d,k⟩
    change (if x = y then A x b d * ν c k else 0) = (if x = y then A x b d else 0) * ν c k
    by_cases h : x = y <;> simp [h]
  have hm : (∑ x, A x ⊗ₖ ν) = (∑ x, A x) ⊗ₖ ν := by
    ext ⟨i,c⟩ ⟨j,d⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  rw [conditionalQ, hj, reindex_subentropy, hm, calibratedGap, pinch_gram A hA,
    calibrated_rectangular_gram ν hν, row_average A hA]

end Papers.arxiv_2611_30220.Ancilla
