/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SeparatedSmoothing
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! # The inverse kernel away from a fixed spectral edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open scoped BoundedContinuousFunction

/-- A continuous function with values in the interval from zero to M as a bounded function. -/
def boundedOfRange (g : C(ℝ, ℝ)) (M : ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound g M (fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [(hg x).1, (hg y).2], by linarith only [(hg x).2, (hg y).1]⟩)

/-- The piecewise linear cutoff equals one to the left of e−2τ and zero to the right of e−τ. -/
noncomputable def fixedEdgeCutoff (e τ : ℝ) : ℝ →ᵇ ℝ :=
  boundedOfRange ⟨fun x ↦ max 0 (min 1 ((e-τ-x)/τ)), by fun_prop⟩ 1
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fixedEdgeCutoff_spec (e : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∀ x, 0 ≤ fixedEdgeCutoff e τ x ∧ fixedEdgeCutoff e τ x ≤ 1) ∧
    (∀ x, x ≤ e-2*τ → fixedEdgeCutoff e τ x = 1) ∧
    (∀ x, e-τ ≤ x → fixedEdgeCutoff e τ x = 0) := by
  refine ⟨fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_⟩
  · intro x hx
    change max 0 (min 1 ((e-τ-x)/τ)) = 1
    rw [min_eq_left ((le_div_iff₀ hτ).mpr (by linarith)), max_eq_right zero_le_one]
  · intro x hx
    change max 0 (min 1 ((e-τ-x)/τ)) = 0
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hτ.le))

/-- Reciprocal distance to the evaluation point with the denominator bounded below. -/
noncomputable def clampedInverse (t₀ τ : ℝ) (hτ : 0 < τ) : ℝ →ᵇ ℝ :=
  boundedOfRange ⟨fun x ↦ (max τ (t₀-x))⁻¹,
    ((continuous_const.max (continuous_const.sub continuous_id)).inv₀
      (fun x ↦ (hτ.trans_le (le_max_left τ (t₀-x))).ne'))⟩ τ⁻¹
    (fun _ ↦ ⟨inv_nonneg.mpr (hτ.le.trans (le_max_left _ _)), inv_anti₀ hτ (le_max_left _ _)⟩)

/-- The denominator is clamped at τ, giving a bounded continuous test on the whole line. -/
noncomputable def cutoffInverseTest (χ : ℝ →ᵇ ℝ) (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) : ℝ →ᵇ ℝ :=
  χ * clampedInverse t₀ τ hτ

theorem cutoffInverseTest_apply (χ : ℝ →ᵇ ℝ) {t₀ e τ : ℝ} (hτ : 0 < τ) (he : e ≤ t₀)
    (hzero : ∀ x, e-τ ≤ x → χ x = 0) (x : ℝ) :
    cutoffInverseTest χ t₀ hτ x = χ x * (t₀-x)⁻¹ := by
  change χ x * (max τ (t₀-x))⁻¹ = χ x * (t₀-x)⁻¹
  by_cases hx : e-τ ≤ x
  · simp [hzero x hx]
  · rw [max_eq_right (by linarith : τ ≤ t₀-x)]

/-- Perturbing t and smoothing the inverse give separate errors on the cutoff support. -/
theorem abs_smoothed_sub_cutoffInverseTest_le (χ : ℝ →ᵇ ℝ) {η t t₀ e τ : ℝ}
    (hτ : 0 < τ) (he : e ≤ t₀) (hunit : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hzero : ∀ x, e-τ ≤ x → χ x = 0) (ht : |t-t₀| ≤ τ/2) (x : ℝ) :
    |χ x * smoothedInverseWeight η (t-x) - cutoffInverseTest χ t₀ hτ x| ≤
      η^2/(τ/2)^3 + |t-t₀|/(τ/2)^2 := by
  rw [cutoffInverseTest_apply χ hτ he hzero]
  by_cases hx : e-τ ≤ x
  · simp only [hzero x hx, zero_mul, sub_zero, abs_zero]
    positivity
  have hg : 0 < τ/2 := half_pos hτ
  have h₁ : τ/2 ≤ t-x := by linarith only [hx, he, (abs_le.mp ht).1]
  have h₂ : τ/2 ≤ t₀-x := by linarith only [hx, he, hτ]
  have hp₁ := hg.trans_le h₁
  have hp₂ := hg.trans_le h₂
  have hshift : |(t-x)⁻¹ - (t₀-x)⁻¹| ≤ |t-t₀|/(τ/2)^2 := by
    have id : (t-x)⁻¹ - (t₀-x)⁻¹ = -(t-t₀)/((t-x)*(t₀-x)) := by
      field_simp [hp₁.ne', hp₂.ne']
      ring
    rw [id, abs_div, abs_neg, abs_of_pos (mul_pos hp₁ hp₂)]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hg)
    rw [sq]
    exact mul_le_mul h₁ h₂ hg.le hp₁.le
  rw [← mul_sub, abs_mul, abs_of_nonneg (hunit x).1]
  calc χ x * _ ≤ |smoothedInverseWeight η (t-x) - (t₀-x)⁻¹| :=
         mul_le_of_le_one_left (abs_nonneg _) (hunit x).2
       _ ≤ |smoothedInverseWeight η (t-x) - (t-x)⁻¹| + |(t-x)⁻¹ - (t₀-x)⁻¹| := abs_sub_le _ _ _
       _ ≤ _ := add_le_add (abs_smoothedInverseWeight_sub_inv_le η hg (h₁.trans (le_abs_self _)))
         hshift

end Papers.arxiv_2612_50207
