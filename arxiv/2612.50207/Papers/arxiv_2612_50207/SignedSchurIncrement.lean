/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSchurDerivativeOrder
import Mathlib.Tactic

/-! # Finite increments of the signed sample Schur matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {r p q : ℕ}

/-- Between two positive spectral parameters, the Schur increment equals the interval
length times the derivative at their geometric mean. This identity also holds at equality. -/
theorem signedSampleSchur_increment_eq_smul_deriv (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u =
      (v-u) • deriv (signedSampleSchur n X Y x y) (Real.sqrt (u*v)) := by
  have hpos := mul_pos hu hv
  rw [deriv_signedSampleSchur n X Y x y (Real.sqrt_pos.mpr hpos).ne']
  simp only [signedSampleSchur,signedSampleSchurDerivative,Real.sq_sqrt hpos.le,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,smul_sub,smul_add,smul_smul]
  match_scalars <;> field_simp [hu.ne',hv.ne']
  ring

/-- Uniform Löwner bounds on the derivative give the corresponding bounds for every
increment above a positive lower endpoint. -/
theorem signedSampleSchur_increment_of_deriv_bounds (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y : ℝ) {a C : ℝ} (ha : 0 < a)
    (hD : ∀ t, a ≤ t → x • 1 ≤ deriv (signedSampleSchur n X Y x y) t ∧
      deriv (signedSampleSchur n X Y x y) t ≤ C • 1) {u v : ℝ}
    (hu : a ≤ u) (huv : u ≤ v) :
    (x*(v-u)) • 1 ≤ signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u ∧
      signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u ≤ (C*(v-u)) • 1 := by
  have hu₀ := ha.trans_le hu
  have hmid : u ≤ Real.sqrt (u*v) := Real.le_sqrt_of_sq_le (by
    simpa only [sq] using mul_le_mul_of_nonneg_left huv hu₀.le)
  obtain ⟨hl,hr⟩ := hD _ (hu.trans hmid)
  rw [signedSampleSchur_increment_eq_smul_deriv n X Y x y hu₀ (hu₀.trans_le huv)]
  have hlen := sub_nonneg.mpr huv
  constructor
  · simpa only [smul_smul,mul_comm (v-u) x] using smul_le_smul_of_nonneg_left hl hlen
  · simpa only [smul_smul,mul_comm (v-u) C] using smul_le_smul_of_nonneg_left hr hlen

/-- A single bound on the first-view Gram matrix controls all ordered positive
endpoints with the same constant as in the derivative bound. -/
theorem signedSampleSchur_increment_order (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x : ℝ) {y a M : ℝ}
    (hn : 0 < n) (hy : 0 < y) (ha : 0 < a) (hGram : (n:ℝ)⁻¹ • (Xᵀ*X) ≤ M • 1)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) :
    let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
    (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ ((x+(1+(a^2)⁻¹)*M)*(v-u)) • 1 := by
  apply signedSampleSchur_increment_of_deriv_bounds n X Y x y ha _ hu huv
  intro t ht
  rw [deriv_signedSampleSchur n X Y x y (ha.trans_le ht).ne']
  exact signedSampleSchurDerivative_order n X Y x hn hy ha ht hGram

end Papers.arxiv_2612_50207
