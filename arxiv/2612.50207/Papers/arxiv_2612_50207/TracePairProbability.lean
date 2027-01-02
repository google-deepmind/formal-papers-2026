/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Joint convergence from the mean absolute errors of two equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory Set
open scoped Topology

/-- If two residuals tend to zero in mean absolute value and small residuals force the
pair to be close to its target, the pair converges in probability on varying sample spaces. -/
theorem tracePair_tendsToZeroInProbability_of_residuals {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (f : ∀ n, Fin 2 → Ω n → ℝ) (Z : ∀ n, Ω n → ℝ × ℝ) (z : ℝ × ℝ)
    (hI : ∀ a, ∀ᶠ n in atTop, Integrable (fun ω ↦ |f n a ω|) (P n))
    (hL : ∀ a, Tendsto (fun n ↦ ∫ ω, |f n a ω| ∂P n) atTop (𝓝 0))
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ ω,
      |f n 0 ω| < δ → |f n 1 ω| < δ → dist (Z n ω) z < ε) :
    TendsToZeroInProbability P (fun n ω ↦ dist (Z n ω) z) := by
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := hclose ε hε
  let bad (a : Fin 2) n := {ω : Ω n | δ ≤ |f n a ω|}
  have tail (a : Fin 2) : Tendsto (fun n ↦ P n (bad a n)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (bad a n))).mp
    have hdiv := (hL a).div_const δ
    rw [zero_div] at hdiv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hI a] with n hn
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ abs_nonneg (f n a ω)) hn δ
  have hunion := (tail 0).add (tail 1)
  rw [zero_add] at hunion
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hunion
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc] with n hn
  apply (measure_mono (t := bad 0 n ∪ bad 1 n) ?_).trans (measure_union_le _ _)
  intro ω hω
  change ε ≤ |dist (Z n ω) z| at hω
  rw [abs_of_nonneg dist_nonneg] at hω
  by_cases h₀ : δ ≤ |f n 0 ω|
  · exact Or.inl h₀
  · exact Or.inr (le_of_not_gt fun h₁ ↦ hω.not_gt (hn ω (lt_of_not_ge h₀) h₁))

end Papers.arxiv_2612_50207.SphericalDesign
