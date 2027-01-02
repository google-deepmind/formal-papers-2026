/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Changes in the inverse square root of a shifted sample covariance -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator Ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shifted_sqrt_pos {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {x : ℝ}
    (hx : 0 < x) {t : ℝ} (ht : t ∈ spectrum ℝ S) : 0 < √(t+x) :=
  sqrt_pos.2 (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hS.nonneg ht) hx)

theorem shifted_invSqrt_cont {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {x : ℝ}
    (hx : 0 < x) : ContinuousOn (fun t : ℝ ↦ (√(t+x))⁻¹) (spectrum ℝ S) :=
  (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn.inv₀
    fun _ ht ↦ (shifted_sqrt_pos hS hx ht).ne'

/-- A scalar shift changes the inverse square root through a function of the
original marginal covariance. -/
theorem shifted_invSqrt_eq_cfc (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    {x : ℝ} (hx : 0 < x) :
    CFC.sqrt ((S + x • 1)⁻¹) = cfc (fun t : ℝ ↦ (√(t+x))⁻¹) S := by
  have hself : IsSelfAdjoint S := hS.isHermitian
  have hf := shifted_invSqrt_cont hS hx
  apply CFC.sqrt_unique _ (cfc_nonneg fun t _ ↦ inv_nonneg.mpr (sqrt_nonneg _))
  rw [← cfc_mul _ _ _ hf hf]
  calc
    _ = cfc (fun t : ℝ ↦ (t+x)⁻¹) S := by
      apply cfc_congr
      intro t ht
      change (√(t+x))⁻¹ * (√(t+x))⁻¹ = (t+x)⁻¹
      rw [← _root_.mul_inv_rev,
        mul_self_sqrt (add_nonneg (spectrum_nonneg_of_nonneg hS.nonneg ht) hx.le)]
    _ = (cfc (fun t : ℝ ↦ t+x) S)⁻¹ʳ :=
      cfc_inv (fun t : ℝ ↦ t+x) S
        (fun t ht ↦ (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hS.nonneg ht) hx).ne')
        (continuous_id.add continuous_const).continuousOn hself
    _ = _ := by
      have hshift : cfc (fun t : ℝ ↦ t+x) S = S + x • 1 := by
        simpa only [cfc_id' ℝ S hself, Algebra.algebraMap_eq_smul_one] using
          cfc_add_const x (fun t : ℝ ↦ t) S (ha := hself)
      rw [hshift, nonsing_inv_eq_ringInverse]

/-- The scalar estimate comes from rationalizing the difference of inverse square roots. -/
theorem invSqrt_shift_sub_le {t ℓ x y : ℝ} (ht : 0 ≤ t) (hℓ : 0 < ℓ) (hx : ℓ ≤ x)
    (hy : ℓ ≤ y) : |(√(t+x))⁻¹ - (√(t+y))⁻¹| ≤ |x-y| / (2*ℓ*√ℓ) := by
  let a := √(t+x)
  let b := √(t+y)
  have h₀ := Real.sqrt_pos.2 hℓ
  have h₁ : √ℓ ≤ a := sqrt_le_sqrt (by linarith)
  have h₂ : √ℓ ≤ b := sqrt_le_sqrt (by linarith)
  have ha := h₀.trans_le h₁
  have hb := h₀.trans_le h₂
  have hs := add_pos ha hb
  have hab : ℓ ≤ a*b := by
    simpa only [mul_self_sqrt hℓ.le] using mul_le_mul h₁ h₂ h₀.le ha.le
  have hden : 2*ℓ*√ℓ ≤ a*b*(a+b) := by
    calc
      _ = ℓ * (√ℓ + √ℓ) := by ring
      _ ≤ _ := mul_le_mul hab (add_le_add h₁ h₂) (by positivity) (by positivity)
  have hid : a⁻¹ - b⁻¹ = (y-x)/(a*b*(a+b)) := by
    field_simp
    nlinarith only [sq_sqrt (show 0 ≤ t+x by linarith), sq_sqrt (show 0 ≤ t+y by linarith)]
  change |a⁻¹ - b⁻¹| ≤ _
  rw [hid, abs_div, abs_of_pos (mul_pos (mul_pos ha hb) hs), abs_sub_comm y x]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- An operator norm bound for the inverse square root under a positive scalar shift. -/
theorem shiftedInverseSqrt_norm_le (S : Matrix ι ι ℝ) (hS : S.PosSemidef) {ℓ x : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) : ‖CFC.sqrt ((S + x • 1)⁻¹)‖ ≤ 1 / √ℓ := by
  rw [shifted_invSqrt_eq_cfc S hS (hℓ.trans_le hx)]
  apply norm_cfc_le (by positivity)
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)), one_div]
  exact inv_anti₀ (sqrt_pos.2 hℓ) (sqrt_le_sqrt (by
    have := spectrum_nonneg_of_nonneg hS.nonneg ht
    linarith))

/-- Two scalar shifts at least ℓ have a dimension-independent inverse-square-root bound. -/
theorem shiftedInverseSqrt_sub_norm_le (S : Matrix ι ι ℝ) (hS : S.PosSemidef) {ℓ x y : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    ‖CFC.sqrt ((S + x • 1)⁻¹) - CFC.sqrt ((S + y • 1)⁻¹)‖ ≤ |x-y| / (2*ℓ*√ℓ) := by
  rw [shifted_invSqrt_eq_cfc S hS (hℓ.trans_le hx), shifted_invSqrt_eq_cfc S hS (hℓ.trans_le hy),
    ← cfc_sub _ _ _ (shifted_invSqrt_cont hS (hℓ.trans_le hx))
      (shifted_invSqrt_cont hS (hℓ.trans_le hy))]
  apply norm_cfc_le (by positivity)
  intro t ht
  exact invSqrt_shift_sub_le (spectrum_nonneg_of_nonneg hS.nonneg ht) hℓ hx hy

end Papers.arxiv_2612_50207
