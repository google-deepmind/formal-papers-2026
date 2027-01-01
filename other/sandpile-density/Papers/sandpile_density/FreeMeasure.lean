module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.BallWindow
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# From a bound on test functions to a density

Continuous cutoffs between a compact set and an open neighbourhood
transfer the test bound to compact sets. Inner regularity then extends
the same estimate to all measurable sets.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Set
open scoped ENNReal BoundedContinuousFunction

namespace SandpileIntegration

variable {d : ℕ}

private theorem free_compact_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hμ : ∀ φ : Space d →ᵇ ℝ, HasCompactSupport (⇑φ) → (∀ x, 0 ≤ φ x) →
      (∫ x, φ x ∂μ) ≤ (2 * (d : ℝ)) * ∫ x, φ x)
    {K : Set (Space d)} (hK : IsCompact K) :
    μ K ≤ ENNReal.ofReal (2 * (d : ℝ)) * volume K := by
  have hfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  have bound : ∀ ε : ℝ, 0 < ε →
      μ.real K ≤ (2 * (d : ℝ)) * (volume.real K + ε) := by
    intro ε hε
    obtain ⟨U, hKU, hU, hvol⟩ :=
      K.exists_isOpen_lt_add hfin (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨f, hfK, hfU, hfs, hf⟩ :=
      exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr hKU)
    let φ : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f
      f.continuous 1 (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
        exact (hf x).2)
    have h₁ : μ.real K ≤ ∫ x, φ x ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const 1).indicator hK.measurableSet)
        (φ.continuous.integrable_of_hasCompactSupport hfs) fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact (hfK hx).ge
      · rw [indicator_of_notMem hx]
        exact (hf x).1
    have h₂ : (∫ x, φ x) ≤ volume.real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono (φ.continuous.integrable_of_hasCompactSupport hfs)
        ((integrableOn_const hvol.ne_top).integrable_indicator hU.measurableSet) fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (hf x).2
      · rw [indicator_of_notMem hx]
        exact (hfU hx).le
    have h₃ : volume.real U ≤ volume.real K + ε := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨hfin, ENNReal.ofReal_ne_top⟩) hvol.le
      rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at h
    exact h₁.trans ((hμ φ hfs (fun x => (hf x).1)).trans
      (mul_le_mul_of_nonneg_left (h₂.trans h₃) (by positivity)))
  have ht : Tendsto (fun ε : ℝ => 2 * (d : ℝ) * (volume.real K + ε)) (𝓝[>] 0)
      (𝓝 (2 * (d : ℝ) * volume.real K)) := by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq, add_zero] using (h.const_add (volume.real K)).const_mul (2 * (d : ℝ))
  have hm := ge_of_tendsto ht (eventually_nhdsWithin_of_forall bound)
  calc
    μ K = ENNReal.ofReal (μ.real K) := (ENNReal.ofReal_toReal (measure_ne_top μ K)).symm
    _ ≤ ENNReal.ofReal (2 * (d : ℝ) * volume.real K) := ENNReal.ofReal_le_ofReal hm
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (d : ℝ)), measureReal_def,
        ENNReal.ofReal_toReal hfin]

/-- Every measurable region carries at most `2d` times its volume. -/
theorem free_le_smul_volume (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hμ : ∀ φ : Space d →ᵇ ℝ, HasCompactSupport (⇑φ) → (∀ x, 0 ≤ φ x) →
      (∫ x, φ x ∂μ) ≤ (2 * (d : ℝ)) * ∫ x, φ x) :
    μ ≤ ENNReal.ofReal (2 * (d : ℝ)) • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [hs.measure_eq_iSup_isCompact μ, smul_apply, smul_eq_mul]
  refine iSup₂_le fun K hKs => iSup_le fun hK => ?_
  exact (free_compact_bound μ hμ hK).trans (mul_le_mul_right (measure_mono hKs) _)

theorem free_absoluteContinuity (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hμ : ∀ φ : Space d →ᵇ ℝ, HasCompactSupport (⇑φ) → (∀ x, 0 ≤ φ x) →
      (∫ x, φ x ∂μ) ≤ (2 * (d : ℝ)) * ∫ x, φ x) :
    μ ≪ volume :=
  Measure.absolutelyContinuous_of_le_smul (free_le_smul_volume μ hμ)

/-- Taking a real-valued version of the derivative changes it only on a null set. -/
theorem free_density (μ : Measure (Space d)) [IsFiniteMeasure μ] (h : μ ≪ volume) :
    μ = volume.withDensity (fun x => ENNReal.ofReal ((μ.rnDeriv volume x).toReal)) := by
  calc
    μ = volume.withDensity (μ.rnDeriv volume) := (Measure.withDensity_rnDeriv_eq μ volume h).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
      exact (ENNReal.ofReal_toReal hx.ne).symm

end SandpileIntegration

end

end Papers.sandpile_density
