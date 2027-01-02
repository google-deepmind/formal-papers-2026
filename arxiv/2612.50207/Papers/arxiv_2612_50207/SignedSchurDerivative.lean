/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSampleSchurFormula
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Derivative of the sample Schur complement in the spectral parameter -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

variable {r p q : ℕ}

/-- The derivative of the signed sample Schur matrix with respect to the spectral
parameter at fixed data and penalties. -/
noncomputable def signedSampleSchurDerivative (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  x • 1 + (n:ℝ)⁻¹ • (Xᵀ*(1 + (t^2)⁻¹ • ridgeHatMatrix n Y y)*X)

/-- The derivative exists in operator norm at every nonzero spectral parameter. -/
theorem signedSampleSchur_hasDerivAt (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (signedSampleSchur n X Y x y) (signedSampleSchurDerivative n X Y x y t) t := by
  let A := x • (1 : Matrix (Fin p) (Fin p) ℝ) + (n:ℝ)⁻¹ • (Xᵀ*X)
  let B := (n:ℝ)⁻¹ • (Xᵀ*ridgeHatMatrix n Y y*X)
  have eqn : signedSampleSchur n X Y x y = fun s : ℝ ↦ s • A - s⁻¹ • B := by
    funext s
    simp only [signedSampleSchur,A,B,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,smul_sub,smul_add,smul_smul]
    module
  have d := ((hasDerivAt_id t).smul_const A).sub ((hasDerivAt_inv ht).smul_const B)
  rw [eqn]
  apply d.congr_deriv
  simp only [signedSampleSchurDerivative,A,B,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,smul_add,smul_smul]
  module

/-- The operator-norm derivative in its usual `deriv` form. -/
theorem deriv_signedSampleSchur (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y : ℝ) {t : ℝ} (ht : t ≠ 0) :
    deriv (signedSampleSchur n X Y x y) t = signedSampleSchurDerivative n X Y x y t :=
  (signedSampleSchur_hasDerivAt n X Y x y ht).deriv

/-- Differentiating the Schur complement formed directly from the four blocks
of the shifted pencil gives the same formula throughout the positive half-line. -/
theorem samplePencil_schurComplement_hasDerivAt (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x : ℝ) {y t : ℝ} (hn : 0 < n)
    (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦
      let K := SphericalDesign.bulkShiftedPencil n (fromCols X Y) x y u
      K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁)
      (signedSampleSchurDerivative n X Y x y t) t := by
  apply (signedSampleSchur_hasDerivAt n X Y x y ht.ne').congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact samplePencil_schurComplement_eq_signedSampleSchur n X Y x hy hu hn

end Papers.arxiv_2612_50207
