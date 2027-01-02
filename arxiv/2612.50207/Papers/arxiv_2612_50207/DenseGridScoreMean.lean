/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BoundedRegretMean
import Mathlib.Tactic

/-! # Mean convergence of the selected squared correlations -/

@[expose] public section

namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private theorem score_mean_of_probability_limit
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Ω n → ℝ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hm : ∀ n, Measurable (F n)) (hu : ∀ n w, F n w ∈ Icc 0 1)
    (hp : TendsToZeroInProbability P (fun n w ↦ F n w - t)) :
    Tendsto (fun n ↦ ∫ w, |F n w - t| ∂P n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ w, F n w ∂P n) atTop (𝓝 t) := by
  let R (n : ℕ) (w : Ω n) := |F n w - t|
  have hRm (n) : Measurable (R n) := continuous_abs.measurable.comp ((hm n).sub measurable_const)
  have hRu (n) (w : Ω n) : R n w ∈ Icc 0 1 := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith only [(hu n w).1, (hu n w).2, ht.1, ht.2]
  have hRp : TendsToZeroInProbability P R := by
    intro ε he
    simpa only [R, abs_abs] using hp ε he
  have hl := mean_of_bounded_regret P R hRm hRu hRp
  refine ⟨hl, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hl.eventually_lt_const he] with n hn
  have hi : Integrable (F n) (P n) := Integrable.of_bound (hm n).aestronglyMeasurable 1
    (.of_forall fun w ↦ (Real.norm_of_nonneg (hu n w).1).trans_le (hu n w).2)
  have eq : (∫ w, F n w ∂P n) - t = ∫ w, F n w - t ∂P n := by
    rw [integral_sub hi (integrable_const t)]
    simp
  rw [Real.dist_eq, eq]
  exact abs_integral_le_integral_abs.trans_lt hn

/-- For measurable selected fresh and reported squared correlations, convergence
in probability to the oracle value implies convergence in mean absolute error
and convergence of expectations. -/
theorem denseGrid_score_pair_mean
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (fresh reported : ∀ n, Ω n → ℝ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hfm : ∀ n, Measurable (fresh n)) (hrm : ∀ n, Measurable (reported n))
    (hfu : ∀ n w, fresh n w ∈ Icc 0 1) (hru : ∀ n w, reported n w ∈ Icc 0 1)
    (hf : TendsToZeroInProbability P (fun n w ↦ fresh n w - t))
    (hr : TendsToZeroInProbability P (fun n w ↦ reported n w - t)) :
    (Tendsto (fun n ↦ ∫ w, |fresh n w - t| ∂P n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ w, fresh n w ∂P n) atTop (𝓝 t)) ∧
    (Tendsto (fun n ↦ ∫ w, |reported n w - t| ∂P n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ w, reported n w ∂P n) atTop (𝓝 t)) :=
  ⟨score_mean_of_probability_limit P fresh ht hfm hfu hf,
    score_mean_of_probability_limit P reported ht hrm hru hr⟩

end Papers.arxiv_2612_50207.SphericalDesign
