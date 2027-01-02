/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Expected regret on events of probability tending to one -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

theorem probability_of_nonnegative_tail
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (D : ∀ n, Ω n → ℝ) (hD : ∀ᶠ n in atTop, Integrable (D n) (P n))
    (hD0 : ∀ n ω, 0 ≤ D n ω)
    (hmean : Tendsto (fun n ↦ ∫ ω, D n ω ∂P n) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n ↦ P n {ω | s ≤ D n ω}) atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ _)).mp
  have hu : Tendsto (fun n ↦ (∫ ω, D n ω ∂P n) / s) atTop (𝓝 0) := by
    simpa using hmean.div_const s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hD] with n hn
  apply (le_div_iff₀ hs).mpr
  simpa [mul_comm, measureReal_def] using
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hD0 n)) hn s

theorem mean_of_bounded_regret
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Ω n → ℝ) (hR : ∀ n, Measurable (R n))
    (hunit : ∀ n ω, R n ω ∈ Icc 0 1) (hprob : TendsToZeroInProbability P R) :
    Tendsto (fun n ↦ ∫ ω, R n ω ∂P n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro t ht
  let S (n : ℕ) : Set (Ω n) := {ω | t / 2 ≤ |R n ω|}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hR n))
  have ht2 : 0 < t / 2 := by positivity
  have htail : Tendsto (fun n ↦ (P n).real (S n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ _)).mpr (hprob _ ht2)
  filter_upwards [htail.eventually_lt_const ht2] with n hn
  have hpos : 0 ≤ ∫ ω, R n ω ∂P n := integral_nonneg (fun ω ↦ (hunit n ω).1)
  have hint : Integrable (R n) (P n) := by
    refine Integrable.of_bound (hR n).aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro ω
    simpa [Real.norm_eq_abs, abs_of_nonneg (hunit n ω).1] using (hunit n ω).2
  let I := (S n).indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable I (P n) := (integrable_const _).indicator (hS n)
  have hle : (∫ ω, R n ω ∂P n) ≤ ∫ ω, t / 2 + I ω ∂P n := by
    apply integral_mono hint ((integrable_const _).add hi)
    intro ω
    by_cases hω : ω ∈ S n
    · simpa [I, indicator_of_mem hω] using
        (show R n ω ≤ t / 2 + 1 by linarith [(hunit n ω).2])
    · have hsmall : |R n ω| < t / 2 := lt_of_not_ge hω
      simpa [I, indicator_of_notMem hω] using (le_abs_self (R n ω)).trans hsmall.le
  rw [integral_add (integrable_const _) hi] at hle
  simp [I, integral_indicator (hS n)] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  linarith

/-- A local regret bound on high-probability events gives vanishing expected regret.
The residual needs only a vanishing first moment, and the shift only convergence
in probability. Neither the exceptional event nor the shift needs a moment bound. -/
theorem bounded_regret_mean_of_good_events
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R D X : ∀ n, Ω n → ℝ) (G : ∀ n, Set (Ω n))
    {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η)
    (hR : ∀ n, Measurable (R n)) (hunit : ∀ n ω, R n ω ∈ Icc 0 1)
    (hD : ∀ᶠ n in atTop, Integrable (D n) (P n)) (hD0 : ∀ n ω, 0 ≤ D n ω)
    (hmean : Tendsto (fun n ↦ ∫ ω, D n ω ∂P n) atTop (𝓝 0))
    (hX : TendsToZeroInProbability P X) (hG : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0))
    (hbound : ∀ n ω, ω ∈ G n → |X n ω| < η →
      R n ω ≤ a * Real.sqrt (D n ω) + b * |X n ω|) :
    TendsToZeroInProbability P R ∧ Tendsto (fun n ↦ ∫ ω, R n ω ∂P n) atTop (𝓝 0) := by
  suffices h : TendsToZeroInProbability P R from ⟨h, mean_of_bounded_regret P R hR hunit h⟩
  intro t ht
  let s := t / 2 / a
  let u := min η (t / 2 / b)
  have hs : 0 < s := by dsimp [s]; positivity
  have hu : 0 < u := lt_min hη (by positivity)
  have htails := (hG.add (probability_of_nonnegative_tail P D hD hD0 hmean (s ^ 2)
    (sq_pos_of_pos hs))).add (hX u hu)
  simp only [zero_add] at htails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htails
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  let U := (G n)ᶜ ∪ {ω | s ^ 2 ≤ D n ω}
  let V : Set (Ω n) := {ω | u ≤ |X n ω|}
  have hsub : {ω | t ≤ |R n ω|} ⊆ U ∪ V := by
    intro ω hω
    by_contra hn
    have hU : ω ∉ U := fun h ↦ hn (Or.inl h)
    have hx : |X n ω| < u := lt_of_not_ge (fun h ↦ hn (Or.inr h))
    have hg : ω ∈ G n := by
      by_contra hg
      exact hU (Or.inl hg)
    have hd : D n ω < s ^ 2 := lt_of_not_ge (fun h ↦ hU (Or.inr h))
    have hd' : Real.sqrt (D n ω) < s := by
      simpa [Real.sqrt_sq hs.le] using Real.sqrt_lt_sqrt (hD0 n ω) hd
    have hd'' : a * Real.sqrt (D n ω) < t / 2 := by
      simpa [mul_comm] using (lt_div_iff₀ ha).mp hd'
    have hx' : b * |X n ω| < t / 2 := by
      simpa [mul_comm] using (lt_div_iff₀ hb).mp (hx.trans_le (min_le_right _ _))
    have hr := hbound n ω hg (hx.trans_le (min_le_left _ _))
    change t ≤ |R n ω| at hω
    rw [abs_of_nonneg (hunit n ω).1] at hω
    linarith
  exact (measure_mono hsub).trans ((measure_union_le U V).trans
    (add_le_add (measure_union_le _ _) le_rfl))

end Papers.arxiv_2612_50207
