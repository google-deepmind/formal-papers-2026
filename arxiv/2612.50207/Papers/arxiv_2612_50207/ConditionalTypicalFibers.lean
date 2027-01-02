/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneMarginalTransfer
import Mathlib.Tactic

/-! # Integrating conditional tail estimates on a common typical event -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- A common measurable subset of two typical events with vanishing failure
probability. Outer measures suffice in the assumptions. -/
theorem exists_measurable_common_typical_event {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (P : ∀ n, Measure (Y n)) [∀ n, IsFiniteMeasure (P n)] (A : Bool → ∀ n, Set (Y n))
    (hA : ∀ c, Tendsto (fun n ↦ P n (A c n)ᶜ) atTop (𝓝 0)) :
    ∃ G : ∀ n, Set (Y n), (∀ n, MeasurableSet (G n)) ∧
      Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) ∧ ∀ c n, G n ⊆ A c n := by
  let bad := fun c n ↦ toMeasurable (P n) (A c n)ᶜ
  let G := fun n ↦ (bad false n ∪ bad true n)ᶜ
  have hm (c n) : MeasurableSet (bad c n) := measurableSet_toMeasurable ..
  refine ⟨G, fun n ↦ ((hm false n).union (hm true n)).compl, ?_, ?_⟩
  · have hu : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n ↦ P n (A false n)ᶜ + P n (A true n)ᶜ) atTop (𝓝 0) by
          simpa only [add_zero] using (hA false).add (hA true))
        (fun _ ↦ zero_le)
      intro n
      simpa only [G, compl_compl, bad, measure_toMeasurable] using
        measure_union_le (μ := P n) (bad false n) (bad true n)
    exact (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mpr hu
  · intro c n y hy
    by_contra hc
    have hbad := subset_toMeasurable (P n) (A c n)ᶜ hc
    cases c
    · exact hy (Or.inl hbad)
    · exact hy (Or.inr hbad)

/-- Integrating over the typical second-view event preserves the conditional
polynomial tail bound with the same exponent and constant. -/
theorem prod_restricted_tail_le_of_good_fiber {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (PY : Measure Y) (PX : Measure X) [IsProbabilityMeasure PY] [IsProbabilityMeasure PX]
    {G : Set Y} (hG : MeasurableSet G) {S : Set (Y × X)} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 ≤ ε) (hfiber : ∀ y ∈ G, PX.real (Prod.mk y ⁻¹' S) ≤ ε) :
    (PY.prod PX).real (Prod.fst ⁻¹' G ∩ S) ≤ ε := by
  let A : Set (Y × X) := Prod.fst ⁻¹' G ∩ S
  have hA : MeasurableSet A := (measurable_fst hG).inter hS
  have h : (PY.prod PX) A ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply hA]
    calc
      _ ≤ ∫⁻ (_ : Y), ENNReal.ofReal ε ∂PY := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ G
        · have hb := ENNReal.ofReal_le_ofReal (hfiber y hy)
          rw [ofReal_measureReal] at hb
          exact (measure_mono (show Prod.mk y ⁻¹' A ⊆ Prod.mk y ⁻¹' S from
            fun _ hx ↦ hx.2)).trans hb
        · have hempty : Prod.mk y ⁻¹' A = ∅ := by
            ext x
            simp [A, hy]
          simp [hempty]
      _ = _ := by simp
  simpa only [measureReal_def, ENNReal.toReal_ofReal hε] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end Papers.arxiv_2612_50207
