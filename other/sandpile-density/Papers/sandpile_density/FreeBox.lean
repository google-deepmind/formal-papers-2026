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

public import Papers.sandpile_density.GrainTest
public import Papers.sandpile_density.BallWindow

/-!
# Window counts for an arbitrary weak limit

For a compact window with null boundary, a finite limiting measure is
determined there by bounded continuous tests from below and above.
The normalization by the Euclidean volume comes after this approximation.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Set BoundedContinuousFunction
open scoped ENNReal

namespace SandpileIntegration

private theorem finite_cutoff {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {K U : Set (Space d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : Space d →ᵇ ℝ,
      (∀ x, K.indicator (fun _ => (1 : ℝ)) x ≤ f x) ∧
      (∀ x, f x ≤ U.indicator (fun _ => (1 : ℝ)) x) ∧
      μ.real K ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ μ.real U := by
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
  have hi : Integrable f μ := f.continuous.integrable_of_hasCompactSupport hfs
  have hKi : Integrable (K.indicator (1 : Space d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hK.measurableSet
  have hUi : Integrable (U.indicator (1 : Space d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hU.measurableSet
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp
    (hfs.isCompact_range f.continuous).isBounded
  refine ⟨mkOfBound f C hC, hlo, hhi, ?_, ?_⟩
  · change μ.real K ≤ ∫ x, f x ∂μ
    simpa only [integral_indicator_one hK.measurableSet] using integral_mono hKi hi hlo
  · change (∫ x, f x ∂μ) ≤ μ.real U
    simpa only [integral_indicator_one hU.measurableSet] using integral_mono hi hUi hhi

private theorem finite_cutoffs {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {J : Set (Space d)} (hJ : IsCompact J) (hb : μ (frontier J) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f g : Space d →ᵇ ℝ,
      (∀ x, f x ≤ J.indicator (fun _ => (1 : ℝ)) x) ∧
      (∀ x, J.indicator (fun _ => (1 : ℝ)) x ≤ g x) ∧
      μ.real J - δ ≤ (∫ x, f x ∂μ) ∧ (∫ x, g x ∂μ) ≤ μ.real J + δ := by
  have hin := measure_interior_of_null_frontier hb
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨K, hsub, hK, hKμ⟩ :=
    isOpen_interior.measurableSet.exists_isCompact_lt_add (measure_ne_top μ (interior J)) hδ'
  obtain ⟨U, hJU, hU, hUμ⟩ := J.exists_isOpen_lt_add (measure_ne_top μ J) hδ'
  obtain ⟨f, _, hfJ, hfi, _⟩ := finite_cutoff μ hK isOpen_interior hsub
  obtain ⟨g, hgJ, _, _, hgi⟩ := finite_cutoff μ hJ hU hJU
  refine ⟨f, g, ?_, hgJ, ?_, ?_⟩
  · intro x
    refine (hfJ x).trans ?_
    by_cases hx : x ∈ interior J
    · rw [indicator_of_mem hx, indicator_of_mem (interior_subset hx)]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  · rw [hin] at hKμ
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩) hKμ.le
    rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le] at h
    exact (sub_le_iff_le_add.mpr h).trans hfi
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ J, ENNReal.ofReal_ne_top⟩) hUμ.le
    rw [ENNReal.toReal_add (measure_ne_top μ J) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ.le] at h
    exact hgi.trans h

/-- Along a weakly convergent subsequence, each box whose boundary carries
no limiting mass has a convergent average height per unit volume. -/
theorem free_box_average {d : ℕ} {ω : Config d} {o : Site d} {u : ℕ → Site d → ℕ}
    (ho : o ∈ infiniteCluster ω) (hu : ∀ᶠ n in atTop, IsOdometer ω o n (u n))
    {s : ℕ → ℕ} (hs : StrictMono s) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hμ : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n => (s n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o (s n) (u (s n)) x : ℝ) * φ (scaledPosition d o (s n) x))
      atTop (𝓝 (∫ x, φ x ∂μ)))
    (a b : Fin d → ℝ) (hb : μ (frontier (axisBox a b)) = 0) :
    Tendsto (fun n => (∑ x ∈ boxCluster ω a b o (s n),
        ((heights ω o (s n) (u (s n)) x).toNat : ℝ)) / (s n * volume.real (axisBox a b)))
      atTop (𝓝 (μ.real (axisBox a b) / volume.real (axisBox a b))) := by
  have hm : Tendsto (fun n => (s n : ℝ)⁻¹ * (∑ x ∈ boxCluster ω a b o (s n),
        ((heights ω o (s n) (u (s n)) x).toNat : ℝ))) atTop (𝓝 (μ.real (axisBox a b))) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hδ := half_pos hε
    obtain ⟨f, g, hlo, hhi, hfi, hgi⟩ :=
      finite_cutoffs μ (J := axisBox a b) (compact_real_box a b).1 hb hδ
    filter_upwards [hs.tendsto_atTop.eventually hu,
      hs.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℕ)),
      Metric.tendsto_nhds.mp (hμ f) (ε / 2) hδ,
      Metric.tendsto_nhds.mp (hμ g) (ε / 2) hδ] with n hn hnpos hf hg
    have hl := grain_test_mono ho hn hlo
    have hh := grain_test_mono ho hn hhi
    have hU : ∀ x, x ∈ boxCluster ω a b o (s n) ↔
        x ∈ infiniteCluster ω ∧ scaledPosition d o (s n) x ∈ axisBox a b :=
      fun _ => mem_boxCluster hnpos
    rw [grain_indicator_sum hn hU] at hl hh
    rw [Real.dist_eq, abs_lt] at hf hg ⊢
    exact ⟨by linarith only [hf.1, hl, hfi], by linarith only [hg.2, hh, hgi]⟩
  refine (hm.div_const (volume.real (axisBox a b))).congr fun n => ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SandpileIntegration

end

end Papers.sandpile_density
