/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.UniformMass

public section

/-!
# Neutral cuts avoiding all tile endpoints

Uniform occupation yields good times in every sufficiently long translated
interval, even after removing an arbitrary countable endpoint set. This
does not supply population coordinates for a cut: those must be registered
at an actual common vertex separately.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.pisot.Pisot.Geometry

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]
open Papers.pisot.Pisot.Native

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]

theorem exists_good_time_avoiding_countable
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ (y : Y) (E : Set ℝ),
      E.Countable → ∃ t ∈ Ioc 0 T, φ t y ∉ B ∧ t ∉ E := by
  obtain ⟨T₀, hT₀, hocc⟩ := uniform_orbit_occupation φ hB hnull
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT y E hE
  have hTp : 0 < T := hT₀.trans_le hT
  have hocc' := hocc T hT y
  rw [← orbitWindowEvent_real φ hB.measurableSet T hTp.le y] at hocc'
  have hregion : volume.real (orbitWindowEvent φ B T y) ≤ T / 2 := by
    have h := (div_le_iff₀ hTp).mp
      (show volume.real (orbitWindowEvent φ B T y) / T ≤ 1 / 2 by
        simpa only [div_eq_mul_inv, mul_comm] using hocc')
    linarith
  by_contra hn
  push Not at hn
  have hsub : Ioc 0 T ⊆ orbitWindowEvent φ B T y ∪ E := by
    intro t ht
    by_cases hb : φ t y ∈ B
    · exact Or.inl ⟨ht, hb⟩
    · exact Or.inr (hn t ht hb)
  have hmeasure : volume (Ioc 0 T) ≤ volume (orbitWindowEvent φ B T y) := by
    calc
      volume (Ioc 0 T) ≤ volume (orbitWindowEvent φ B T y ∪ E) := measure_mono hsub
      _ ≤ volume (orbitWindowEvent φ B T y) + volume E := measure_union_le _ _
      _ = volume (orbitWindowEvent φ B T y) := by rw [hE.measure_zero volume, add_zero]
  have hreal := ENNReal.toReal_mono (orbitWindowEvent_measure_ne_top φ B T y) hmeasure
  change volume.real (Ioc 0 T) ≤ volume.real (orbitWindowEvent φ B T y) at hreal
  rw [Real.volume_real_Ioc_of_le hTp.le, sub_zero] at hreal
  linarith

/-- Good times can be chosen uniformly in every translated interval. -/
theorem exists_good_time_in_translated_interval
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ (a : ℝ) (y : Y) (E : Set ℝ),
      E.Countable → ∃ t ∈ Ioc a (a + T), φ t y ∉ B ∧ t ∉ E := by
  obtain ⟨T₀, hT₀, hgood⟩ := exists_good_time_avoiding_countable φ hB hnull
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT a y E hE
  let E' := (fun s : ℝ => s - a) '' E
  obtain ⟨t, ht, hnot, havoid⟩ := hgood T hT (φ a y) E' (hE.image _)
  refine ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · simpa only [add_comm a t, φ.map_add] using hnot
  · intro h
    apply havoid
    exact ⟨a + t, h, by ring⟩

/-- There are neutral cuts on both sides of any prescribed bounded region.
The endpoint exclusion is countable; no finite-endpoint fiction is used
for a complete bi-infinite tiling. -/
theorem exists_two_neutral_cuts
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0)
    (y : Y) (E : Set ℝ) (hE : E.Countable) (A D : ℝ) :
    ∃ a b : ℝ, a < A ∧ D < b ∧ φ a y ∉ B ∧ φ b y ∉ B ∧ a ∉ E ∧ b ∉ E := by
  obtain ⟨T₀, hT₀, hgood⟩ := exists_good_time_in_translated_interval φ hB hnull
  obtain ⟨a, ha, hagood, haE⟩ := hgood T₀ le_rfl (A - T₀ - 1) y E hE
  obtain ⟨b, hb, hbgood, hbE⟩ := hgood T₀ le_rfl D y E hE
  exact ⟨a, b, by linarith [ha.2], hb.1, hagood, hbgood, haE, hbE⟩

end Papers.pisot.Pisot.Geometry
