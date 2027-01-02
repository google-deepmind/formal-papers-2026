/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BoundedRegretMean
import Mathlib.Tactic

/-! # Comparing regrets on a common event in two experiments -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

/-- Replacing the sample size by its number of residual contrasts preserves the aspect ratio. -/
theorem aspect_ratio_contrast_count (f : ℕ → ℕ) {a : ℝ}
    (h : Tendsto (fun n ↦ (f n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun m ↦ (f (m+1) : ℝ) / m) atTop (𝓝 a) := by
  have hsucc := (tendsto_add_atTop_iff_nat 1).2 h
  have hinv := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hc : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hprod := hsucc.mul hc
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  push_cast
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h0, h1]

variable {D Z : Type*} [MeasurableSpace D] [MeasurableSpace Z]
    {P : Measure D} {Q : Measure Z}
    {T : D → Z} {R : D → ℝ} {r : Z → ℝ} {E : Set Z}

/-- If two regrets agree off an exceptional event, a tail probability in the first
experiment is bounded by the corresponding tail and the exceptional probability in the second. -/
theorem contrast_regret_tail_le (hT : MeasurePreserving T P Q)
    (heq : ∀ᵐ d ∂P, T d ∉ E → R d = r (T d)) (t : ℝ) :
    P {d | t ≤ |R d|} ≤ Q {z | t ≤ |r z|} + Q E := by
  refine (measure_mono_ae (t := T ⁻¹' {z | t ≤ |r z|} ∪ T ⁻¹' E) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (hT.measure_preimage_le _) (hT.measure_preimage_le _)))
  filter_upwards [heq] with d hd
  intro ht
  by_cases h : T d ∈ E
  · exact Or.inr h
  · exact Or.inl (show t ≤ |r (T d)| from (hd h) ▸ ht)

/-- For regrets in the unit interval, the exceptional probability also bounds the
increase in mean regret. The exceptional set may be arbitrary. -/
theorem contrast_regret_mean_le [IsProbabilityMeasure Q] (hT : MeasurePreserving T P Q)
    (hR : Integrable R P) (hR₁ : ∀ d, R d ≤ 1) (hr : Measurable r)
    (hr₀ : ∀ z, 0 ≤ r z) (hr₁ : ∀ z, r z ≤ 1)
    (heq : ∀ᵐ d ∂P, T d ∉ E → R d = r (T d)) :
    (∫ d, R d ∂P) ≤ (∫ z, r z ∂Q) + Q.real E := by
  classical
  let B := toMeasurable Q E
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  let I := B.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable I Q := (integrable_const _).indicator hB
  have hs : Integrable r Q := Integrable.of_bound hr.aestronglyMeasurable 1
    (.of_forall fun z ↦ by simpa [Real.norm_of_nonneg (hr₀ z)] using hr₁ z)
  let F := fun z ↦ r z + I z
  have hf : Integrable F Q := hs.add hi
  have hb : (∫ d, R d ∂P) ≤ ∫ d, F (T d) ∂P := by
    apply integral_mono_ae hR (hT.integrable_comp_of_integrable hf)
    filter_upwards [heq] with d hd
    change R d ≤ r (T d) + I (T d)
    by_cases hz : T d ∈ B
    · rw [show I (T d) = 1 from indicator_of_mem hz _]
      exact (hR₁ d).trans (le_add_of_nonneg_left (hr₀ _))
    · rw [show I (T d) = 0 from indicator_of_notMem hz _, add_zero]
      exact (hd (fun h ↦ hz (subset_toMeasurable Q E h))).le
  have hmap : (∫ d, F (T d) ∂P) = ∫ z, F z ∂Q := by
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable]
    simpa only [hT.map_eq] using hf.aestronglyMeasurable
  rw [hmap, show (∫ z, F z ∂Q) = (∫ z, r z ∂Q) + ∫ z, I z ∂Q from integral_add hs hi] at hb
  simpa [I, B, integral_indicator hB, measureReal_def] using hb

section Limits

variable {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]

/-- A finite-sample comparison in probability and mean transfers both limits as soon
as the exceptional probability vanishes. -/
theorem contrast_regret_tendsto_of_bounds (P : ∀ n, Measure (Ω n)) (Q : ∀ n, Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (Q n)] (R : ∀ n, Ω n → ℝ) (Y : ∀ n, Ξ n → ℝ)
    (E : ∀ n, Set (Ξ n)) (hnonneg : ∀ n d, 0 ≤ R n d)
    (hprob : TendsToZeroInProbability Q Y)
    (hmean : Tendsto (fun n ↦ ∫ z, Y n z ∂Q n) atTop (𝓝 0))
    (hgap : Tendsto (fun n ↦ Q n (E n)) atTop (𝓝 0))
    (hcomp : ∀ n, 0 < n →
      (∀ t : ℝ, P n {d | t ≤ |R n d|} ≤ Q n {z | t ≤ |Y n z|} + Q n (E n)) ∧
      (∫ d, R n d ∂P n) ≤ (∫ z, Y n z ∂Q n) + (Q n).real (E n)) :
    TendsToZeroInProbability P R ∧ Tendsto (fun n ↦ ∫ d, R n d ∂P n) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n ↦ (Q n).real (E n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (Q n) (E n))).mpr hgap
  constructor
  · intro t ht
    have hupper := (hprob t ht).add hgap
    rw [zero_add] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun _ ↦ zero_le) ((eventually_gt_atTop 0).mono fun n hn ↦ (hcomp n hn).1 t)
  · have hupper := hmean.add hreal
    rw [zero_add] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun n ↦ integral_nonneg (hnonneg n))
      ((eventually_gt_atTop 0).mono fun n hn ↦ (hcomp n hn).2)

end Limits
end Papers.arxiv_2612_50207
