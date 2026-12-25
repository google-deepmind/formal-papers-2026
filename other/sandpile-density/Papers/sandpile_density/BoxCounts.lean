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

public import Papers.sandpile_density.CompleteCounts

/-!
# Cluster vertices and open edges inside a box

An internal bond is indexed by the endpoint having the smaller coordinate
in its direction. Requiring that the other endpoint is also in the box
counts each internal edge exactly once.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

/-- The vertex density in a translated box tends to the percolation probability. -/
theorem ae_cluster_box_count (hd : d ≠ 0) (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ o : Site d, ‖toEuclidean o‖ ≤ C * scale d n →
          |({x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b}.ncard : ℝ) /
            (n * volume.real (axisBox a b)) - percolationProbability d p| ≤ ε := by
  filter_upwards [ae_complete_box_count hd p (measurableSet_mem_infiniteCluster 0)] with ω hw
  intro a b hab C ε hε
  simpa only [Set.mem_ofPred_eq, mem_infiniteCluster_shiftConfig, zero_add,
    Finset.notMem_empty, false_implies, implies_true, and_true, percolationProbability] using
    hw a b hab ∅ C ε hε

/-- Count internal edges in the positive direction i, including both endpoints
in the membership test for the observation box. -/
theorem ae_direction_box_count (hd : d ≠ 0) (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ i : Fin d,
      ∀ a b : Fin d → ℝ, (∀ j, a j < b j) →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ o : Site d, ‖toEuclidean o‖ ≤ C * scale d n →
          |({x : Site d | (x ∈ infiniteCluster ω ∧ ω (x, i) = true) ∧
              scaledPosition d o n x ∈ axisBox a b ∧
              scaledPosition d o n (x + unitVec i) ∈ axisBox a b}.ncard : ℝ) /
            (n * volume.real (axisBox a b)) -
            (percolation d p).real
              {ω | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true}| ≤ ε := by
  refine ae_all_iff.mpr fun i => ?_
  have hA : MeasurableSet {ω : Config d | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true} :=
    (measurableSet_mem_infiniteCluster 0).inter
      ((measurable_pi_apply (0, i) : Measurable fun ω : Config d => ω (0, i))
        (measurableSet_singleton true))
  filter_upwards [ae_complete_box_count hd p hA] with ω hw
  intro a b hab C ε hε
  filter_upwards [hw a b hab {unitVec i} C ε hε] with n hn o ho
  have he (x : Site d) : shiftConfig x ω (0, i) = ω (x, i) := by
    simp [shiftConfig]
  simpa only [Set.mem_ofPred_eq, mem_infiniteCluster_shiftConfig, zero_add,
    Finset.mem_singleton, forall_eq, he] using hn o ho

/-- Number of internal open bonds of the infinite cluster. -/
noncomputable def internalBoxEdges (ω : Config d) (a b : Fin d → ℝ)
    (n : ℕ) (o : Site d) : ℕ :=
  ∑ i : Fin d, {x : Site d | (x ∈ infiniteCluster ω ∧ ω (x, i) = true) ∧
    scaledPosition d o n x ∈ axisBox a b ∧
    scaledPosition d o n (x + unitVec i) ∈ axisBox a b}.ncard

/-- The box may move with the source, without fixing any direction of motion. -/
theorem ae_internalBoxEdges (hd : d ≠ 0) (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ (C : ℝ) (o : ℕ → Site d), (∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) →
        Tendsto (fun n : ℕ => (internalBoxEdges ω a b n (o n) : ℝ) /
          (n * volume.real (axisBox a b))) atTop
          (𝓝 (∑ i : Fin d, (percolation d p).real
            {ω | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true})) := by
  filter_upwards [ae_direction_box_count hd p] with ω hw
  intro a b hab C o ho
  simp only [internalBoxEdges, Nat.cast_sum, Finset.sum_div]
  refine tendsto_finsetSum _ fun i _ => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hw i a b hab C _ (half_pos hε), ho] with n hn hno
  rw [Real.dist_eq]
  exact (hn (o n) hno).trans_lt (half_lt_self hε)

end SandpileIntegration

end

end Papers.sandpile_density
