/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EqualPriorSubentropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The binary expansion at a pure spectrum in Section 3.3. -/
public section
noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace Papers.arxiv_2611_30220.NearPureBinary
open Representations ClassicalCurve BinarySpectra

/-- A uniform remainder estimate retaining the endpoint logarithm. -/
theorem binary_near_pure_remainder {u : ℝ} (hu : u ∈ Ioo 0 (1 / 4)) :
    |phi 0 u - (u + u ^ 2 * (Real.log u + 1 / 2))| ≤
      (8 + 4 * |Real.log u|) * u ^ 3 := by
  have h0 := hu.1
  have h1 := hu.2
  have hp : 0 < 1 - u := by linarith
  have hd : 0 < 1 - 2*u := by linarith
  let r := u + u^2/2 + Real.log (1-u)
  have hr : |r| ≤ 2*u^3 := by
    have h := Real.abs_log_sub_add_sum_range_le
      (x := u) (by rw [abs_of_pos h0]; linarith) 2
    norm_num [Finset.sum_range_succ, abs_of_pos h0] at h
    refine h.trans ((div_le_iff₀ hp).2 ?_)
    nlinarith [mul_nonneg (pow_nonneg h0.le 3) (show 0 ≤ 1-2*u by linarith)]
  have hs : (1-u)^2 ≤ 1 := by
    nlinarith [mul_nonneg h0.le (show 0 ≤ 2-u by linarith)]
  have hp0 : 0 ≤ u^3 := pow_nonneg h0.le _
  have he : phi 0 u - (u + u^2*(Real.log u+1/2)) =
      (-(1-u)^2*r + u^3*(1+u/2+2*Real.log u)) / (1-2*u) := by
    rw [binary_curve_log ⟨h0,by linarith⟩]
    dsimp [r]
    apply (eq_div_iff hd.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have ha : |-(1-u)^2*r| ≤ 2*u^3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ 1 * |r| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ _ := by simpa using hr
  have hc : |1 + u/2 + 2*Real.log u| ≤ 2 + 2*|Real.log u| := by
    calc
      _ ≤ |1 + u/2| + |2*Real.log u| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_pos (by linarith : 0 < 1+u/2), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith
  have hb := mul_le_mul_of_nonneg_left hc hp0
  rw [he, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2*u^3 + u^3*(2+2*|Real.log u|) := by
      rw [abs_mul (u^3), abs_of_nonneg hp0]
      exact add_le_add ha hb
    _ ≤ (8+4*|Real.log u|)*u^3*(1-2*u) := by
      have hh := mul_nonneg (show 0 ≤ (8+4*|Real.log u|)*u^3 by positivity)
        (show 0 ≤ 1-2*u-1/2 by linarith)
      linarith

/-- Equation (sharp), with the stated second-order coefficient and logarithmic remainder. -/
theorem binary_curve_near_pure_expansion :
    (fun u : ℝ ↦ phi 0 u - (u + u ^ 2 * (Real.log u + 1 / 2))) =O[𝓝[>] (0 : ℝ)]
      (fun u ↦ u ^ 3 * |Real.log u|) := by
  refine isBigO_iff.mpr ⟨12, ?_⟩
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 (min (1/4) (Real.exp (-1))) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, lt_min (by norm_num) (Real.exp_pos _)⟩
  filter_upwards [hs] with u hu
  have he := (lt_min_iff.mp hu.2).2
  have hl := Real.log_le_log hu.1 he.le
  rw [Real.log_exp] at hl
  have hlarge : 1 ≤ |Real.log u| := by linarith [neg_abs_le (Real.log u)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (abs_nonneg _))]
  apply (binary_near_pure_remainder ⟨hu.1,(lt_min_iff.mp hu.2).1⟩).trans
  nlinarith [mul_nonneg (pow_nonneg hu.1.le 3) (sub_nonneg.mpr hlarge)]

/-- Classical subentropy of the literal two-coordinate probability vector in (sharp). -/
theorem binary_near_pure_expansion :
    (fun u : ℝ ↦ classicalSubentropy ![1 - u, u] - (u + u ^ 2 * (Real.log u + 1 / 2)))
      =O[𝓝[>] (0 : ℝ)]
      (fun u ↦ u ^ 3 * |Real.log u|) := by
  have h (u : ℝ) : classicalSubentropy ![1-u,u] = phi 0 u := by
    unfold phi classicalSubentropy Papers.arxiv_2611_30220.Representations.matrixSubentropy
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [Papers.arxiv_2611_30220.Representations.kernel_diagonal _ t ht.ne',
      Papers.arxiv_2611_30220.Representations.kernel_diagonal _ t ht.ne']
    simp [extremalVector, Fin.prod_univ_two, Fintype.prod_option]
  simpa only [h] using binary_curve_near_pure_expansion

end Papers.arxiv_2611_30220.NearPureBinary
