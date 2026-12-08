/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.TileIntegral
public import Papers.pisot.Pisot.Geometry

public section

/-!
# From uniform occupation to the mass of actual native chains

The domination hypothesis is a statement about every positioned whole tile.
It must be proved from native packet geometry before this theorem can yield
the small cycle in the candidate Pisot argument.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.pisot.Pisot.Native

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Times in `(0,T]` at which the orbit of `y` belongs to `B`. -/
@[expose] def orbitWindowEvent (φ : Flow ℝ Y) (B : Set Y) (T : ℝ) (y : Y) : Set ℝ :=
  Ioc 0 T ∩ (fun t => φ t y) ⁻¹' B

theorem measurableSet_orbitWindowEvent
    (φ : Flow ℝ Y) {B : Set Y} (hB : MeasurableSet B) (T : ℝ) (y : Y) :
    MeasurableSet (orbitWindowEvent φ B T y) :=
  measurableSet_Ioc.inter (hB.preimage
    (φ.continuous continuous_id continuous_const).measurable)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem orbitWindowEvent_measure_ne_top
    (φ : Flow ℝ Y) (B : Set Y) (T : ℝ) (y : Y) :
    volume (orbitWindowEvent φ B T y) ≠ ⊤ :=
  ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne

theorem orbitWindowEvent_real
    (φ : Flow ℝ Y) {B : Set Y} (hB : MeasurableSet B)
    (T : ℝ) (hT : 0 ≤ T) (y : Y) :
    volume.real (orbitWindowEvent φ B T y) =
      ∫ t in 0..T, B.indicator (fun _ => (1 : ℝ)) (φ t y) := by
  rw [← integral_indicator_one (measurableSet_orbitWindowEvent φ hB T y)]
  rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases ht : t ∈ Ioc 0 T
  · by_cases hb : φ t y ∈ B
    · simp [orbitWindowEvent, ht, hb]
    · simp [orbitWindowEvent, ht, hb]
  · simp [orbitWindowEvent, ht]

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Uniform small mass follows from actual whole-tile domination by a closed
event null for every invariant probability. The chain and orbit start are
both allowed to vary with the interval length. -/
theorem uniform_native_mass_from_occupation
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0)
    (ℓ : Letter → ℝ) (m N : ℝ) (hm : 0 < m) (hN : 0 < N)
    (hlen : ∀ i, m ≤ ℓ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ (y : Y) (C : Chain),
      (∀ t, tileMass ℓ C t ≤
        (orbitWindowEvent φ B T y).indicator (fun _ => N) t) →
      Strip.chainL1 C ≤ ε * T := by
  let δ : ℝ := ε * m / N
  have hδ : 0 < δ := div_pos (mul_pos hε hm) hN
  obtain ⟨T₀, hT₀, hocc⟩ := Papers.pisot.Pisot.Geometry.uniform_orbit_occupation φ hB hnull hδ
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT y C hdom
  have hTp : 0 < T := hT₀.trans_le hT
  have hmass := chainL1_le_of_tileMass_domination ℓ C m N hm.le hlen
    (orbitWindowEvent φ B T y) (measurableSet_orbitWindowEvent φ hB.measurableSet T y)
    (orbitWindowEvent_measure_ne_top φ B T y) hdom
  have hocc' := hocc T hT y
  rw [← orbitWindowEvent_real φ hB.measurableSet T hTp.le y] at hocc'
  have hregion : volume.real (orbitWindowEvent φ B T y) ≤ δ * T := by
    apply (div_le_iff₀ hTp).mp
    simpa only [div_eq_mul_inv, mul_comm] using hocc'
  have hbound : m * Strip.chainL1 C ≤ m * (ε * T) := by
    calc
      m * Strip.chainL1 C ≤ N * volume.real (orbitWindowEvent φ B T y) := hmass
      _ ≤ N * (δ * T) := mul_le_mul_of_nonneg_left hregion hN.le
      _ = m * (ε * T) := by
        dsimp [δ]
        field_simp [hN.ne']
  by_contra h
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left (lt_of_not_ge h) hm)


/-- The analytic small-growth conclusion, with every geometric premise
displayed. In particular this does not construct a nonzero closed cycle or
assume that a native packet automatically gives the domination premise. -/
theorem normalized_native_mass_tendsto_zero
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0)
    (ℓ : Letter → ℝ) (m N : ℝ) (hm : 0 < m) (hN : 0 < N)
    (hlen : ∀ i, m ≤ ℓ i)
    (β L : ℝ) (hβ : 1 < β) (hL : 0 < L)
    (C : ℕ → Chain) (y : ℕ → Y)
    (hdom : ∀ n t, tileMass ℓ (C n) t ≤
      (orbitWindowEvent φ B (L * β ^ n) (y n)).indicator (fun _ => N) t) :
    Tendsto (fun n => Strip.chainL1 (C n) / β ^ n) atTop (𝓝 0) := by
  have hβp : 0 < β := zero_lt_one.trans hβ
  have hC (n : ℕ) : 0 ≤ Strip.chainL1 (C n) :=
    Finset.sum_nonneg (fun i _ => Strip.l1_nonneg _)
  have hgrows : Tendsto (fun n : ℕ => L * β ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hL (tendsto_pow_atTop_atTop_of_one_lt hβ)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have heps : 0 < ε / (2 * L) := div_pos hε (mul_pos (by norm_num) hL)
  obtain ⟨T₀, _, hbound⟩ := uniform_native_mass_from_occupation
    φ hB hnull ℓ m N hm hN hlen heps
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hgrows.eventually (eventually_ge_atTop T₀))
  refine ⟨n₀, ?_⟩
  intro n hn
  have hb := hbound (L * β ^ n) (hn₀ n hn) (y n) (C n) (hdom n)
  have heq : ε / (2 * L) * (L * β ^ n) = (ε / 2) * β ^ n := by
    field_simp [hL.ne']
  rw [heq] at hb
  have hfrac : Strip.chainL1 (C n) / β ^ n ≤ ε / 2 :=
    (div_le_iff₀ (pow_pos hβp n)).mpr hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hC n) (pow_pos hβp n).le)]
  exact lt_of_le_of_lt hfrac (half_lt_self hε)


variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Uniform small mass follows from actual whole-tile domination by a closed
event null for every invariant probability. The chain and orbit start are
both allowed to vary with the interval length. -/
theorem uniform_native_mass_from_occupation_ae
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0)
    (ℓ : Letter → ℝ) (m N : ℝ) (hm : 0 < m) (hN : 0 < N)
    (hlen : ∀ i, m ≤ ℓ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, ∀ (y : Y) (C : Chain),
      (∀ᵐ t ∂volume, tileMass ℓ C t ≤
        (orbitWindowEvent φ B T y).indicator (fun _ => N) t) →
      Strip.chainL1 C ≤ ε * T := by
  let δ : ℝ := ε * m / N
  have hδ : 0 < δ := div_pos (mul_pos hε hm) hN
  obtain ⟨T₀, hT₀, hocc⟩ := Papers.pisot.Pisot.Geometry.uniform_orbit_occupation φ hB hnull hδ
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT y C hdom
  have hTp : 0 < T := hT₀.trans_le hT
  have hmass := chainL1_le_of_tileMass_domination_ae ℓ C m N hm.le hlen
    (orbitWindowEvent φ B T y) (measurableSet_orbitWindowEvent φ hB.measurableSet T y)
    (orbitWindowEvent_measure_ne_top φ B T y) hdom
  have hocc' := hocc T hT y
  rw [← orbitWindowEvent_real φ hB.measurableSet T hTp.le y] at hocc'
  have hregion : volume.real (orbitWindowEvent φ B T y) ≤ δ * T := by
    apply (div_le_iff₀ hTp).mp
    simpa only [div_eq_mul_inv, mul_comm] using hocc'
  have hbound : m * Strip.chainL1 C ≤ m * (ε * T) := by
    calc
      m * Strip.chainL1 C ≤ N * volume.real (orbitWindowEvent φ B T y) := hmass
      _ ≤ N * (δ * T) := mul_le_mul_of_nonneg_left hregion hN.le
      _ = m * (ε * T) := by
        dsimp [δ]
        field_simp [hN.ne']
  by_contra h
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left (lt_of_not_ge h) hm)


/-- The analytic small-growth conclusion, with every geometric premise
displayed. In particular this does not construct a nonzero closed cycle or
assume that a native packet automatically gives the domination premise. -/
theorem normalized_native_mass_tendsto_zero_ae
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) →
        (μ : Measure Y) B = 0)
    (ℓ : Letter → ℝ) (m N : ℝ) (hm : 0 < m) (hN : 0 < N)
    (hlen : ∀ i, m ≤ ℓ i)
    (β L : ℝ) (hβ : 1 < β) (hL : 0 < L)
    (C : ℕ → Chain) (y : ℕ → Y)
    (hdom : ∀ n, ∀ᵐ t ∂volume, tileMass ℓ (C n) t ≤
      (orbitWindowEvent φ B (L * β ^ n) (y n)).indicator (fun _ => N) t) :
    Tendsto (fun n => Strip.chainL1 (C n) / β ^ n) atTop (𝓝 0) := by
  have hβp : 0 < β := zero_lt_one.trans hβ
  have hC (n : ℕ) : 0 ≤ Strip.chainL1 (C n) :=
    Finset.sum_nonneg (fun i _ => Strip.l1_nonneg _)
  have hgrows : Tendsto (fun n : ℕ => L * β ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hL (tendsto_pow_atTop_atTop_of_one_lt hβ)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have heps : 0 < ε / (2 * L) := div_pos hε (mul_pos (by norm_num) hL)
  obtain ⟨T₀, _, hbound⟩ := uniform_native_mass_from_occupation_ae
    φ hB hnull ℓ m N hm hN hlen heps
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hgrows.eventually (eventually_ge_atTop T₀))
  refine ⟨n₀, ?_⟩
  intro n hn
  have hb := hbound (L * β ^ n) (hn₀ n hn) (y n) (C n) (hdom n)
  have heq : ε / (2 * L) * (L * β ^ n) = (ε / 2) * β ^ n := by
    field_simp [hL.ne']
  rw [heq] at hb
  have hfrac : Strip.chainL1 (C n) / β ^ n ≤ ε / 2 :=
    (div_le_iff₀ (pow_pos hβp n)).mpr hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hC n) (pow_pos hβp n).le)]
  exact lt_of_le_of_lt hfrac (half_lt_self hε)



end Papers.pisot.Pisot.Native

end
