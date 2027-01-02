/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedResolventPerturbation
import Mathlib.Tactic

/-! # A two-resolvent bound for changes in a real trace weight -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℝ
local notation "CMat" => Matrix d d ℂ

/-- The reference resolvent at a purely imaginary spectral parameter and zero matrix
has purely imaginary trace against every real matrix weight. -/
theorem fittedWeightedResolventTrace_zero_re (n : ℕ) (W : Mat) {η : ℝ} (hη : 0 < η) :
    (fittedWeightedResolventTrace n 0 W 0 η).re = 0 := by
  let k : ℂ := -((η:ℂ)*Complex.I)
  have hk : k ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') Complex.I_ne_zero)
  have hinv : (k • (1 : CMat))⁻¹ = k⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hk, one_smul]
  have htr : (W.map Complex.ofReal).trace = (W.trace : ℂ) :=
    (AddMonoidHom.map_trace Complex.ofRealHom W).symm
  have hz : (0 : Mat).map Complex.ofReal = 0 := map_zero (Complex.ofRealHom.mapMatrix (m := d))
  have zeroShift : (0 : Mat).map Complex.ofReal - ((0:ℂ) + (η:ℂ)*Complex.I) • 1 =
      k • (1 : CMat) := by simp [hz, k]
  unfold fittedWeightedResolventTrace
  rw [Complex.ofReal_zero, zeroShift, hinv, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul, htr]
  simp [k, Complex.mul_re, Complex.inv_re]

/-- Subtracting the purely imaginary reference resolvent supplies two powers of
the bandwidth in the real part, including for bandwidths above one. -/
theorem fittedWeightedResolventTrace_abs_re_le (n : ℕ) (H W : Mat) (hH : H.IsHermitian)
    (s : ℝ) (hHs : ‖H‖ ≤ 1) (hs : |s| ≤ 1) {η : ℝ} (hη : 0 < η) :
    |(fittedWeightedResolventTrace n H W s η).re| ≤
      ((Fintype.card d : ℝ)/n)*(2/η^2)*‖W‖ := by
  let Z := fittedWeightedResolventTrace n H W s η
  let Z₀ := fittedWeightedResolventTrace n 0 W 0 η
  have h₀ : Z₀.re = 0 := fittedWeightedResolventTrace_zero_re n W hη
  have cmp := fittedWeightedResolventTrace_sub_le n H 0 W W hH isHermitian_zero s 0 hη
  simp only [sub_self, norm_zero, zero_div, zero_add, sub_zero] at cmp
  have step : ‖W‖*(‖H‖+|s|)/η^2 ≤ ‖W‖*2/η^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg η)
    exact mul_le_mul_of_nonneg_left (by linarith only [hHs,hs]) (norm_nonneg W)
  calc
    |Z.re| = |(Z-Z₀).re| := by rw [Complex.sub_re, h₀, sub_zero]
    _ ≤ ‖Z-Z₀‖ := Complex.abs_re_le_norm _
    _ ≤ _ := cmp.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans_eq (by ring))

/-- Changes of real weights have an all-bandwidth bound for the real part of the
normalized trace at the same matrix and spectral parameter. -/
theorem fittedWeightedResolventTrace_weight_sub_re_le (n : ℕ) (H W W' : Mat) (hH : H.IsHermitian)
    (s : ℝ) (hHs : ‖H‖ ≤ 1) (hs : |s| ≤ 1) {η : ℝ} (hη : 0 < η) :
    |(fittedWeightedResolventTrace n H W s η).re - (fittedWeightedResolventTrace n H W' s η).re| ≤
      ((Fintype.card d : ℝ)/n)*(2/η^2)*‖W-W'‖ := by
  have hsub : fittedWeightedResolventTrace n H (W-W') s η =
      fittedWeightedResolventTrace n H W s η - fittedWeightedResolventTrace n H W' s η := by
    have hmap : (W-W').map Complex.ofReal = W.map Complex.ofReal - W'.map Complex.ofReal :=
      map_sub (Complex.ofRealHom.mapMatrix (m := d)) W W'
    simp only [fittedWeightedResolventTrace, hmap, trace_sub, mul_sub]
  rw [← Complex.sub_re, ← hsub]
  exact fittedWeightedResolventTrace_abs_re_le n H (W-W') hH s hHs hs hη

end Papers.arxiv_2612_50207
