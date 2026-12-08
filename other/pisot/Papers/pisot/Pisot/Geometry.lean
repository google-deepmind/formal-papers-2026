/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

public section

/-!
# Uniform occupation times for compact real flows

An orbit segment of length `L > 0` carries the pushforward of normalized
Lebesgue measure. A time translation changes a bounded continuous test integral
only through the two ends of the segment.
-/

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Papers.pisot.Pisot.Geometry

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Normalized Lebesgue measure on the time interval `(0, L]`. -/
def timeProbability (L : ℝ) (hL : 0 < L) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal L⁻¹ • volume.restrict (Ioc 0 L), ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
    exact ENNReal.ofReal_one⟩⟩

/-- The occupation probability of a single continuous-time orbit segment. -/
def orbitEmpirical (φ : Flow ℝ Y) (L : ℝ) (hL : 0 < L) (y : Y) : ProbabilityMeasure Y :=
  (timeProbability L hL).map (fun t ↦ φ t y)

/-- Integration against the empirical probability is ordinary time averaging. -/
theorem integral_orbitEmpirical (φ : Flow ℝ Y) (L : ℝ) (hL : 0 < L) (y : Y)
    {f : Y → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂(orbitEmpirical φ L hL y : Measure Y)) =
      L⁻¹ * ∫ t in 0..L, f (φ t y) := by
  have horbit : Measurable (fun t : ℝ ↦ φ t y) :=
    (φ.continuous continuous_id continuous_const).measurable
  rw [orbitEmpirical, ProbabilityMeasure.toMeasure_map,
    integral_map horbit.aemeasurable hf.aestronglyMeasurable, intervalIntegral.integral_of_le hL.le]
  change (∫ t, f (φ t y) ∂(ENNReal.ofReal L⁻¹ • volume.restrict (Ioc 0 L))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le), smul_eq_mul]

/-- Translating an interval of integration leaves at most two endpoint
integrals of length `|s|`. This also holds for negative shifts. -/
theorem interval_shift_bound {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (L s : ℝ) :
    ‖(∫ t in 0..L, g (s + t)) - ∫ t in 0..L, g t‖ ≤ 2 * C * |s| := by
  have bound (a b : ℝ) : ‖∫ t in a..b, g t‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ hC t)
  rw [intervalIntegral.integral_comp_add_left, add_zero,
    intervalIntegral.integral_interval_sub_interval_comm
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  calc
    _ ≤ ‖∫ t in s..0, g t‖ + ‖∫ t in s + L..L, g t‖ := norm_sub_le _ _
    _ ≤ C * |0 - s| + C * |L - (s + L)| := add_le_add (bound _ _) (bound _ _)
    _ = _ := by simp [two_mul, add_mul]

/-- Quantitative invariance of empirical test integrals, uniformly in the
initial point. -/
theorem orbitEmpirical_shift_bound (φ : Flow ℝ Y) (f : Y →ᵇ ℝ) (L : ℝ)
    (hL : 0 < L) (y : Y) (s : ℝ) :
    ‖(∫ z, f (φ s z) ∂(orbitEmpirical φ L hL y : Measure Y)) -
      ∫ z, f z ∂(orbitEmpirical φ L hL y : Measure Y)‖ ≤ L⁻¹ * (2 * ‖f‖ * |s|) := by
  have hs : Continuous (φ s) := φ.continuous_toFun s
  rw [integral_orbitEmpirical φ L hL y (f := fun z ↦ f (φ s z)) (f.continuous.comp hs).measurable,
    integral_orbitEmpirical φ L hL y f.continuous.measurable, ← mul_sub, norm_mul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
  simp only [← φ.map_add]
  exact interval_shift_bound (f.continuous.comp (φ.continuous continuous_id continuous_const))
    (fun t ↦ f.norm_coe_le_norm (φ t y)) L s

/-- A weak limit along growing real intervals is invariant under every real
time shift, even when the initial points vary along the filter. -/
theorem measurePreserving_of_tendsto_orbitEmpirical [HasOuterApproxClosed Y]
    (φ : Flow ℝ Y) {ι : Type*} {l : Filter ι} [l.NeBot] {L : ι → ℝ} {y : ι → Y}
    (hL : ∀ i, 0 < L i) (hgrows : Tendsto L l atTop) {μ : ProbabilityMeasure Y}
    (hμ : Tendsto (fun i ↦ orbitEmpirical φ (L i) (hL i) (y i)) l (𝓝 μ)) (s : ℝ) :
    MeasurePreserving (φ s) (μ : Measure Y) μ := by
  have hs := (φ.continuous_toFun s).measurable
  refine ⟨hs, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hs.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  let ν i := orbitEmpirical φ (L i) (hL i) (y i)
  have hzero : Tendsto (fun i ↦ (∫ z, f (φ s z) ∂(ν i : Measure Y)) -
      ∫ z, f z ∂(ν i : Measure Y)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i ↦ orbitEmpirical_shift_bound φ f (L i) (hL i) (y i) s)
    simpa only [zero_mul, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hgrows).mul_const (2 * ‖f‖ * |s|)
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((H (f.compContinuous ⟨φ s, φ.continuous_toFun s⟩)).sub (H f)) hzero)

/-- For a measurable event, its empirical mass is its fraction of occupation
time along the segment. -/
theorem orbitEmpirical_real (φ : Flow ℝ Y) (L : ℝ) (hL : 0 < L) (y : Y)
    {B : Set Y} (hB : MeasurableSet B) :
    (orbitEmpirical φ L hL y : Measure Y).real B =
      L⁻¹ * ∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ)) (φ t y) := by
  rw [← integral_indicator_one hB]
  exact integral_orbitEmpirical φ L hL y (measurable_const.indicator hB)

/-- A closed set null for every invariant Borel probability has uniformly
vanishing continuous-time occupation on a compact metrizable flow. -/
theorem uniform_orbit_occupation [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) → (μ : Measure Y) B = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ y : Y,
      L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ)) (φ t y)) ≤ ε := by
  by_contra! hbad
  choose L hLn y hy using fun n : ℕ ↦ hbad ((n : ℝ) + 1) (by positivity)
  have hL (n : ℕ) : 0 < L n := lt_of_lt_of_le (by positivity) (hLn n)
  have hgrows : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hLn n))
      tendsto_natCast_atTop_atTop
  let ν n := orbitEmpirical φ (L n) (hL n) (y n)
  obtain ⟨μ, k, hk, hμ⟩ := CompactSpace.tendsto_subseq ν
  have hinv := measurePreserving_of_tendsto_orbitEmpirical φ (L := L ∘ k) (y := y ∘ k)
    (fun i ↦ hL (k i)) (hgrows.comp hk.tendsto_atTop) hμ
  have hμB := hnull μ hinv
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
    (measure_mono_null hB.frontier_subset hμB)
  rw [hμB] at hmass
  have hreal : Tendsto (fun i ↦ (ν (k i) : Measure Y).real B) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmass
  apply hε.not_ge
  apply ge_of_tendsto' hreal
  intro i
  rw [show (ν (k i) : Measure Y).real B = _ from
    orbitEmpirical_real φ (L (k i)) (hL (k i)) (y (k i)) hB.measurableSet]
  exact (hy (k i)).le


end

end Papers.pisot.Pisot.Geometry
