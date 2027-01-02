/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SampleCentering
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-! # The exact sample scatter and Gram matrix in contrast coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp Real

/-- The columns are orthonormal and project onto the sample-centered observation space. -/
def IsCenteringContrast {m : ℕ} (O : Matrix (Fin (m+1)) (Fin m) ℝ) : Prop :=
  Oᵀ * O = 1 ∧ O * Oᵀ = sampleCenter (m+1)

/-- Delete the constant column from a full orthonormal basis. Such a contrast exists
independently of the observed data, also for the zero-dimensional contrast space. -/
theorem exists_centeringContrast (m : ℕ) :
    ∃ O : Matrix (Fin (m+1)) (Fin m) ℝ, IsCenteringContrast O := by
  classical
  let N := m+1
  let b := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  let u : EuclideanSpace ℝ (Fin (m+1)) := toLp 2 (fun _ ↦ (√(N:ℝ))⁻¹)
  have hn : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ _ : Fin N, ((√(N:ℝ))⁻¹)^2) = 1^2
    simp [inv_pow, Real.sq_sqrt hn.le, hn.ne']
  let U := (ℝ ∙ (b 0 - u))ᗮ.reflection
  have hU : U (b 0) = u := Submodule.reflection_sub ((b.orthonormal.1 0).trans hu.symm)
  let A := b.toBasis.toMatrix (b.map U)
  have hcol (i : Fin (m+1)) : A i 0 = (√(N:ℝ))⁻¹ := by
    change U (b 0) i = _
    rw [hU]
  have hc : Aᵀ*A = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      b.toMatrix_orthonormalBasis_conjTranspose_mul_self (b.map U)
  have hr : A*Aᵀ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      b.toMatrix_orthonormalBasis_self_mul_conjTranspose (b.map U)
  let O := A.submatrix id Fin.succ
  refine ⟨O, ?_, ?_⟩
  · ext i j
    have h := congrFun₂ hc i.succ j.succ
    simpa [O, Matrix.mul_apply, Matrix.one_apply] using h
  · ext i j
    have h := congrFun₂ hr i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [transpose_apply, hcol, ← sq, inv_pow, Real.sq_sqrt hn.le] at h
    change (∑ k : Fin m, A i k.succ * A j k.succ) = _
    change _ = (1 : Matrix (Fin N) (Fin N) ℝ) i j - (N:ℝ)⁻¹ * 1
    linarith only [h]

/-- The centered residuals and the m contrast rows have exactly the same scatter. -/
theorem IsCenteringContrast.scatter_eq {m : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) {d : Type*} (Z : Matrix (Fin (m+1)) d ℝ) :
    (sampleCenter (m+1) * Z)ᵀ * (sampleCenter (m+1) * Z) = (Oᵀ * Z)ᵀ * (Oᵀ * Z) := by
  have h (Y : Matrix (Fin m) d ℝ) : (O * Y)ᵀ * (O * Y) = Yᵀ * Y := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO.1, Matrix.one_mul]
  rw [← hO.2, Matrix.mul_assoc]
  exact h _

/-- The original covariance divisor is m+1 and the contrast covariance divisor is m. -/
theorem IsCenteringContrast.empiricalGram_eq {m : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) {d : Type*} (Z : Matrix (Fin (m+1)) d ℝ) :
    empiricalGram (sampleCenter (m+1) * Z) =
      ((m : ℝ)/(m+1 : ℕ)) • empiricalGram (Oᵀ * Z) := by
  unfold empiricalGram
  rw [hO.scatter_eq Z, smul_smul]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

end Papers.arxiv_2612_50207
