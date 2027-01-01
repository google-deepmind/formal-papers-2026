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

public import Papers.sandpile_density.BoxCounts
public import Papers.sandpile_density.BoxDegree
public import Papers.sandpile_density.Foundations.SandpileOneStep
public import Papers.sandpile_density.Foundations.PercolationLocal
public import Papers.sandpile_density.Foundations.PercolationBasic

/-!
# Internal edge density and stable capacity

The observable at a site is its degree minus one on the infinite cluster
and zero elsewhere. Counting internal bonds by their positive coordinate
directions gives the same mean degree after dividing by two.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

/-- Half the conditional mean degree given that the origin lies on the
infinite cluster. The theorem below uses this only for positive density. -/
noncomputable def clusterHalfDegree (d : ℕ) (p : unitInterval) : ℝ :=
  (∫ ω, ({η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator
    (fun η => (degree η 0 : ℝ)) ω) ∂percolation d p) / (2 * percolationProbability d p)

private noncomputable def stableCapacity (ω : Config d) : ℝ :=
  {η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator (fun η => (degree η 0 : ℝ)) ω -
  {η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator (fun _ => (1 : ℝ)) ω

private theorem capacity_bounds (ω : Config d) :
    0 ≤ stableCapacity ω ∧ stableCapacity ω ≤ 2 * d := by
  by_cases h : (0 : Site d) ∈ infiniteCluster ω
  · have hlo : (1 : ℝ) ≤ degree ω 0 := by exact_mod_cast one_le_degree h
    have hhi : (degree ω 0 : ℝ) ≤ 2 * d := by exact_mod_cast degree_le ω 0
    have hmem : ω ∈ {η : Config d | (0 : Site d) ∈ infiniteCluster η} := h
    rw [stableCapacity, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    exact ⟨by linarith, by linarith⟩
  · simp [stableCapacity, h]

private theorem capacity_sum (ω : Config d) (J : Set (Space d)) (n : ℕ) (o : Site d) :
    (∑ᶠ x, stableCapacity (shiftConfig x ω) *
      J.indicator (fun _ => (1 : ℝ)) (scaledPosition d o n x)) =
    ∑ᶠ x ∈ {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ J},
      ((degree ω x : ℝ) - 1) := by
  rw [finsum_mem_def]
  apply finsum_congr
  intro x
  by_cases hx : x ∈ infiniteCluster ω <;> by_cases hy : scaledPosition d o n x ∈ J <;>
    simp [stableCapacity, mem_infiniteCluster_shiftConfig, degree_shiftConfig,
      hx, hy]

private theorem capacity_mean (p : unitInterval) (hθ : 0 < percolationProbability d p) :
    (∫ ω : Config d, stableCapacity ω ∂percolation d p) =
      percolationProbability d p * (2 * clusterHalfDegree d p - 1) := by
  let D := {η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator
    (fun η => (degree η 0 : ℝ))
  have hi : Integrable D (percolation d p) := by
    refine Integrable.mono' (integrable_const (2 * (d : ℝ)))
      (measurable_cluster_degree d).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hhi : (degree ω 0 : ℝ) ≤ 2 * d := by exact_mod_cast degree_le ω 0
    by_cases h : (0 : Site d) ∈ infiniteCluster ω <;> simp [D, h, hhi]
  have hI : (∫ ω, {η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator
      (fun _ => (1 : ℝ)) ω ∂percolation d p) = percolationProbability d p :=
    integral_indicator_one (measurableSet_mem_infiniteCluster 0)
  unfold stableCapacity clusterHalfDegree
  rw [integral_sub hi ((integrable_const _).indicator (measurableSet_mem_infiniteCluster 0)), hI]
  change (∫ ω, D ω ∂percolation d p) - percolationProbability d p =
    percolationProbability d p *
      (2 * ((∫ ω, D ω ∂percolation d p) / (2 * percolationProbability d p)) - 1)
  field_simp

/-- Both limits in the local density estimate use the same conditional
mean degree. These conclusions require no odometer or shape theorem. -/
theorem ae_box_degree_edges (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ (C : ℝ) (o : ℕ → Site d), (∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) →
        Tendsto (fun n : ℕ => (internalBoxEdges ω a b n (o n) : ℝ) /
          (n * volume.real (axisBox a b))) atTop
          (𝓝 (percolationProbability d p * clusterHalfDegree d p)) ∧
        Tendsto (fun n : ℕ =>
          (∑ᶠ x ∈ {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d (o n) n x ∈ axisBox a b},
            ((degree ω x : ℝ) - 1)) / (n * volume.real (axisBox a b))) atTop
          (𝓝 (percolationProbability d p * (2 * clusterHalfDegree d p - 1))) := by
  have hd0 : d ≠ 0 := by omega
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos hpc
  have hc : Measurable (stableCapacity (d := d)) :=
    (measurable_cluster_degree d).sub
      (measurable_const.indicator (measurableSet_mem_infiniteCluster 0))
  filter_upwards [ae_internalBoxEdges hd0 p, ae_scaled_window_observable hd0 p hc
    (fun ω => (capacity_bounds ω).1) (fun ω => (capacity_bounds ω).2)] with ω he hu
  intro a b hab C o ho
  constructor
  · have eq : percolationProbability d p * clusterHalfDegree d p =
        ∑ i : Fin d, (percolation d p).real
          {ω | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true} := by
      rw [clusterHalfDegree, mean_open_degree]
      field_simp
    rw [eq]
    exact he a b hab C o ho
  · obtain ⟨hJ, hfr⟩ := compact_real_box a b
    rw [← capacity_mean p hθ]
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [hu (axisBox a b) hJ hfr (volume_real_box_pos a b hab)
      C _ (half_pos hε), ho] with n hn hno
    have hh := hn (o n) hno
    rw [capacity_sum] at hh
    rw [Real.dist_eq]
    exact hh.trans_lt (half_lt_self hε)

end SandpileIntegration

end

end Papers.sandpile_density
