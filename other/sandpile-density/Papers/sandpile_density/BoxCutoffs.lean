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

public import Papers.sandpile_density.Foundations.PercolationLocal
public import Papers.sandpile_density.Foundations.PercolationRiemannSum
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma

/-! # Continuous bounds on a box indicator

If the boundary has zero volume, the interior and the closed box have
the same volume. Thus inner and outer regularity give compactly supported
bounds with arbitrarily small errors, even when the box has volume zero.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Filter Topology MeasureTheory Set
open scoped ENNReal

namespace SandpileIntegration

private theorem cutoff_between {d : ℕ} {K U : Set (Space d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hμ : volume U ≠ ∞) :
    ∃ f : Space d → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ x, K.indicator (fun _ => (1 : ℝ)) x ≤ f x) ∧
      (∀ x, f x ≤ U.indicator (fun _ => (1 : ℝ)) x) ∧
      volume.real K ≤ (∫ x, f x) ∧ (∫ x, f x) ≤ volume.real U := by
  obtain ⟨f, hfK, hfU, hfs, hf⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
  have hlo : K.indicator (1 : Space d → ℝ) ≤ f := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, hfK hx]
    · rw [indicator_of_notMem hx]
      exact (hf x).1
  have hhi : (f : Space d → ℝ) ≤ U.indicator 1 := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hf x).2
    · rw [indicator_of_notMem hx, hfU hx]
      exact le_rfl
  have hi : Integrable f volume := f.continuous.integrable_of_hasCompactSupport hfs
  have hKi : Integrable (K.indicator (1 : Space d → ℝ)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  have hUi : Integrable (U.indicator (1 : Space d → ℝ)) volume :=
    (integrable_indicator_iff hU.measurableSet).mpr (integrableOn_const hμ)
  refine ⟨f, f.continuous, hfs, hlo, hhi, ?_, ?_⟩
  · simpa only [integral_indicator_one hK.measurableSet] using integral_mono hKi hi hlo
  · simpa only [integral_indicator_one hU.measurableSet] using integral_mono hi hUi hhi

/-- Sandwich the indicator of a compact set of null boundary, with
errors in the two integrals bounded by a prescribed tolerance. -/
theorem box_cutoffs {d : ℕ} {J : Set (Space d)} (hJ : IsCompact J)
    (hb : volume (frontier J) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : Space d → ℝ, Continuous f ∧ HasCompactSupport f ∧
      Continuous g ∧ HasCompactSupport g ∧
      (∀ x, f x ≤ J.indicator (fun _ => (1 : ℝ)) x) ∧
      (∀ x, J.indicator (fun _ => (1 : ℝ)) x ≤ g x) ∧
      volume.real J - ε ≤ (∫ x, f x) ∧ (∫ x, g x) ≤ volume.real J + ε := by
  have hJμ : volume J ≠ ∞ := hJ.measure_lt_top.ne
  have hin := measure_interior_of_null_frontier hb
  have hiμ : volume (interior J) ≠ ∞ := hin.trans_ne hJμ
  have hδ : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨K, hsub, hK, hKμ⟩ :=
    isOpen_interior.measurableSet.exists_isCompact_lt_add hiμ hδ
  obtain ⟨U, hJU, hU, hUμ⟩ := J.exists_isOpen_lt_add hJμ hδ
  obtain ⟨f, hf, hfs, _, hfJ, hfi, _⟩ := cutoff_between hK isOpen_interior hsub hiμ
  obtain ⟨g, hg, hgs, hgJ, _, _, hgi⟩ := cutoff_between hJ hU hJU hUμ.ne_top
  refine ⟨f, g, hf, hfs, hg, hgs, ?_, hgJ, ?_, ?_⟩
  · intro x
    refine (hfJ x).trans ?_
    by_cases hx : x ∈ interior J
    · rw [indicator_of_mem hx, indicator_of_mem (interior_subset hx)]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  · rw [hin] at hKμ
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hK.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩) hKμ.le
    rw [ENNReal.toReal_add hK.measure_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at h
    exact (sub_le_iff_le_add.mpr h).trans hfi
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hJμ, ENNReal.ofReal_ne_top⟩) hUμ.le
    rw [ENNReal.toReal_add hJμ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h
    exact hgi.trans h

end SandpileIntegration

end

end Papers.sandpile_density
