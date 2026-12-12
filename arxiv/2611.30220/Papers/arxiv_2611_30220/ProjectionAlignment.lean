/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalInteriorEquality
public import Papers.arxiv_2611_30220.SpectralVariation

/-!
# Alignment of the pure projection in the interior equality case

Testing the state difference against the pure projection forces its overlap with the
leading spectral projection of the other state to be one.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Set Representations ClassicalCurve MixedQubit
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The state formula in Theorem 13; m+1 is the dimension of the orthogonal complement. -/
@[expose] def extremalMatrix (m : ℕ) (δ : ℝ) (P : Matrix D D ℂ) : Matrix D D ℂ :=
  ((1 - δ : ℝ) : ℂ) • P + ((δ / (m + 1 : ℕ) : ℝ) : ℂ) • (1 - P)

omit [Fintype D] in
theorem extremalMatrix_affine (m : ℕ) (δ : ℝ) (P : Matrix D D ℂ) :
    extremalMatrix m δ P = ((δ / (m + 1 : ℕ) : ℝ) : ℂ) • 1 +
      ((1 - δ - δ / (m + 1 : ℕ) : ℝ) : ℂ) • P := by
  simp only [extremalMatrix, Complex.ofReal_sub, sub_smul, smul_sub]
  abel

theorem interior_leading_gap (m : ℕ) {δ : ℝ} (hu : δ < uniformError m) :
    0 < 1 - δ - δ / (m + 1 : ℕ) := by
  have hb : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hd : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  unfold uniformError at hu
  have h : 1 / ((m + 2 : ℕ) : ℝ) < 1 - δ := by linarith
  have := (div_lt_iff₀ hd).mp h
  apply sub_pos.mpr
  apply (div_lt_iff₀ hb).mpr
  push_cast at *
  nlinarith

/-- If the second state has the extremal shape, the first state's projection is aligned. -/
theorem interior_projection_alignment (m : ℕ) {δ : ℝ} (hu : δ < uniformError m)
    (R S P : Matrix D D ℂ) (hR : R.PosSemidef) (hr2 : R * R = R) (hrt : R.trace = 1)
    (hS : S.PosSemidef) (hst : S.trace = 1) (hp : P.IsHermitian)
    (hp2 : P * P = P) (hpt : P.trace = 1) (hs : S = extremalMatrix m δ P)
    (hd : traceDistance R S ≤ δ) : R = P := by
  have hr := hR.isHermitian
  have hcomp : (1 - R).PosSemidef := by
    have hherm := Matrix.isHermitian_one.sub hr
    have hsq : (1 - R).conjTranspose * (1 - R) = 1 - R := by
      rw [hherm.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hr2]
      abel
    exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - R)
  have ht := (test_le_half_trace_abs (hr.sub hS.isHermitian)
    (by rw [Matrix.trace_sub, hrt, hst, sub_self]) hR hcomp).trans hd
  let a : ℝ := δ / (m + 1 : ℕ)
  have hs' : S = (a : ℂ) • 1 + ((1-δ-a : ℝ) : ℂ) • P :=
    hs.trans (extremalMatrix_affine ..)
  change (R * (R - S)).trace.re ≤ δ at ht
  rw [hs', Matrix.mul_sub, hr2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    hrt] at ht
  simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.add_re, Complex.one_re,
    Complex.ofReal_re, Complex.re_ofReal_mul] at ht
  have hgap : 0 < 1 - δ - a := interior_leading_gap m hu
  have hover : 1 ≤ (R*P).trace.re := by
    by_contra! hn
    nlinarith only [ht, mul_pos hgap (sub_pos.mpr hn)]
  let H := R-P
  have hnorm : (H.conjTranspose*H).trace.re = 2-2*(R*P).trace.re := by
    change ((R-P).conjTranspose*(R-P)).trace.re = _
    rw [(hr.sub hp).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hr2, hp2,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm P R, hrt, hpt]
    simp only [Complex.sub_re, Complex.one_re]
    ring
  have hpos := RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self H).trace_nonneg
  have hlo : 0 ≤ (H.conjTranspose*H).trace.re := hpos.1
  have hz : (H.conjTranspose*H).trace = 0 := Complex.ext
    (show (H.conjTranspose*H).trace.re = 0 by linarith only [hnorm, hover, hlo]) hpos.2
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz : H = 0)

end Papers.arxiv_2611_30220.SpectralContinuity
