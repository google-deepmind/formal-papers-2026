/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Passing a local spectral mass bound to a weak limit -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- A continuous cutoff with a plateau of radius r and support in the window of radius 2r. -/
theorem exists_edgeWindowCutoff (e : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, |x-e| ≤ r → f x = 1) ∧ (∀ x, 2*r ≤ |x-e| → f x = 0) := by
  let g : C(ℝ, ℝ) := ⟨fun x ↦ max 0 (min 1 ((2*r-|x-e|)/r)), by fun_prop⟩
  have hg (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f := BoundedContinuousFunction.mkOfBound g 1 (fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [(hg x).1, (hg y).2], by linarith only [(hg x).2, (hg y).1]⟩)
  refine ⟨f, hg, ?_, ?_⟩
  · intro x hx
    change max 0 (min 1 ((2*r-|x-e|)/r)) = 1
    rw [min_eq_left ((le_div_iff₀ hr).mpr (by linarith)), max_eq_right zero_le_one]
  · intro x hx
    change max 0 (min 1 ((2*r-|x-e|)/r)) = 0
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hr.le))

/-- The empirical upper bound is tested on continuous functions on an enlarged window.
The limit measure may have atoms at either endpoint of the target interval. -/
theorem edgeMass_le_of_weakTestLimits {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (Z : ∀ n, Ω n → (ℝ →ᵇ ℝ) → ℝ) {e r K : ℝ}
    (hr : 0 < r)
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦ Z n ω f - ∫ x, f x ∂μ))
    (hupper : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x, 2*r ≤ |x-e| → f x = 0) → ∀ τ > 0,
        Tendsto (fun n ↦ (P n).real {ω | K*(r*Real.sqrt r)+τ < Z n ω f}) atTop (𝓝 0)) :
    μ.real (Icc (e-r) e) ≤ K*(r*Real.sqrt r) := by
  obtain ⟨f, hunit, hone, hoff⟩ := exists_edgeWindowCutoff e hr
  let m := ∫ x, f x ∂μ
  let B := K*(r*Real.sqrt r)
  have hmass : μ.real (Icc (e-r) e) ≤ m := by
    rw [← integral_indicator_one measurableSet_Icc]
    apply integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Icc)
      (BoundedContinuousFunction.integrable μ f)
    intro x
    by_cases hx : x ∈ Icc (e-r) e
    · rw [indicator_of_mem hx, hone x (abs_le.mpr ⟨by linarith only [hx.1], by
        linarith only [hx.2, hr]⟩)]
    · rw [indicator_of_notMem hx]
      exact (hunit x).1
  apply hmass.trans
  change m ≤ B
  by_contra! h
  let τ := (m-B)/3
  have hτ : 0 < τ := by dsimp [τ]; linarith
  let D := fun n ↦ {ω : Ω n | τ ≤ |Z n ω f - m|}
  let U := fun n ↦ {ω : Ω n | B+τ < Z n ω f}
  have hd : Tendsto (fun n ↦ (P n).real (D n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (D n))).mpr (hweak f τ hτ)
  have hu : Tendsto (fun n ↦ (P n).real (U n)) atTop (𝓝 0) := hupper f hunit hoff τ hτ
  have hs := hd.add hu
  rw [zero_add] at hs
  obtain ⟨n, hn⟩ := (hs.eventually_lt_const zero_lt_one).exists
  have cover : univ ⊆ D n ∪ U n := by
    intro ω _
    by_cases hdω : ω ∈ D n
    · exact Or.inl hdω
    apply Or.inr
    change ¬τ ≤ |Z n ω f - m| at hdω
    have lower := (abs_lt.mp (lt_of_not_ge hdω)).1
    change B+τ < Z n ω f
    dsimp only [τ] at lower ⊢
    linarith
  have hp := (measureReal_mono (μ := P n) cover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hp
  exact (not_lt_of_ge hp) hn

end Papers.arxiv_2612_50207
