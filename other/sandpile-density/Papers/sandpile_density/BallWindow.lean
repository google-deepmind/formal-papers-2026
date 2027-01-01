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

public import Papers.sandpile_density.InnerBox
public import Papers.sandpile_density.ErgodicCounts

/-!
# Lattice and cluster windows

The finite counts use the same closed box, center and scaling as the
spatial ergodic theorem. With no grains the window is empty by convention.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

theorem finite_box_sites (a b : Fin d → ℝ) (o : Site d) {n : ℕ} (hn : 0 < n) :
    {x : Site d | scaledPosition d o n x ∈ axisBox a b}.Finite := by
  have hc : IsCompact (axisBox a b) := (compact_real_box a b).1
  obtain ⟨T, hT⟩ := exists_test_finset (compact_support_indic hc) (scale_pos d hn) (toEuclidean o)
  refine T.finite_toSet.subset fun x hx => hT x ?_
  rw [Set.indicator_of_mem
    (show (scale d n)⁻¹ • (toEuclidean x - toEuclidean o) ∈ axisBox a b from hx)]
  exact one_ne_zero

/-- All lattice sites whose rescaled coordinates lie in the closed box. -/
noncomputable def boxSites (a b : Fin d → ℝ) (o : Site d) (n : ℕ) : Finset (Site d) :=
  if hn : 0 < n then (finite_box_sites a b o hn).toFinset else ∅

theorem mem_boxSites {a b : Fin d → ℝ} {o x : Site d} {n : ℕ} (hn : 0 < n) :
    x ∈ boxSites a b o n ↔ scaledPosition d o n x ∈ axisBox a b := by
  rw [boxSites, dite_eq_left hn, Set.Finite.mem_toFinset]
  rfl

open Classical in
/-- The part of the window belonging to the infinite cluster. -/
noncomputable def boxCluster (ω : Config d) (a b : Fin d → ℝ) (o : Site d) (n : ℕ) :
    Finset (Site d) :=
  (boxSites a b o n).filter (fun x => x ∈ infiniteCluster ω)

theorem mem_boxCluster {ω : Config d} {a b : Fin d → ℝ} {o x : Site d} {n : ℕ}
    (hn : 0 < n) :
    x ∈ boxCluster ω a b o n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b := by
  classical
  rw [boxCluster, Finset.mem_filter, mem_boxSites hn, and_comm]

theorem sum_boxCluster (ω : Config d) (a b : Fin d → ℝ) (o : Site d) {n : ℕ} (hn : 0 < n)
    (f : Site d → ℝ) :
    (∑ x ∈ boxCluster ω a b o n, f x) =
      ∑ᶠ x ∈ {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b}, f x := by
  have he : {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b} =
      ↑(boxCluster ω a b o n) := by
    ext x
    exact (mem_boxCluster hn).symm
  rw [he, finsum_mem_coe_finset]

/-- Restricting a test to the box gives the finite sum over its sites. -/
theorem sum_boxSites (a b : Fin d → ℝ) (o : Site d) {n : ℕ} (hn : 0 < n)
    (f : Site d → ℝ) :
    (∑ x ∈ boxSites a b o n, f x) =
      ∑ᶠ x : Site d, f x * (axisBox a b).indicator (fun _ => (1 : ℝ))
        (scaledPosition d o n x) := by
  rw [finsum_eq_finsetSum_of_support_subset _ (s := boxSites a b o n) ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.indicator_of_mem ((mem_boxSites hn).mp hx), mul_one]
  intro x hx
  refine (mem_boxSites hn).mpr ?_
  by_contra h
  exact hx (by simp [Set.indicator_of_notMem h])

end SandpileIntegration

end

end Papers.sandpile_density
