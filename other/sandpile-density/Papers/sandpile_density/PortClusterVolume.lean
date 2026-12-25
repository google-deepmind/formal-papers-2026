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

public import Papers.sandpile_density.PortClusterHoles
public import Papers.sandpile_density.PortClusterExpect

/-!
# Passing the cycle estimate to the infinite lattice

The cube of radius `n+1` contains every neighbour and every unit square
based at a site of the cube of radius `n`. Its excess volume is negligible
compared with the inner volume as `n` tends to infinity.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology

variable {d n : ℕ}

private lemma box_subset_succ : box d n ⊆ box d (n + 1) := by
  intro x hx
  exact (mem_box_iff x).mpr fun i => Nat.le_succ_of_le ((mem_box_iff x).mp hx i)

private lemma box_step_mem {x : Site d} (hx : x ∈ box d n) (s : Step d) :
    stepSite x s ∈ box d (n + 1) := by
  refine (mem_box_iff _).mpr fun k => ?_
  have hk := (mem_box_iff x).mp hx k
  rcases s with ⟨i, b⟩
  cases b <;> by_cases h : k = i <;>
    simp [stepSite, stepDelta, unitVec, h] at hk ⊢ <;> omega

private lemma box_corner_mem {x : Site d} (hx : x ∈ box d n) {i j : Fin d} (hji : j ≠ i) :
    x + unitVec i + unitVec j ∈ box d (n + 1) := by
  refine (mem_box_iff _).mpr fun k => ?_
  have hk := (mem_box_iff x).mp hx k
  by_cases hki : k = i
  · subst k
    simp [unitVec, hji.symm]
    omega
  by_cases hkj : k = j
  · subst k
    simp [unitVec, hji]
    omega
  · simp [unitVec, hki, hkj]
    omega

private lemma box_volume (d n : ℕ) : (box d n).card = (2 * n + 1) ^ d := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private lemma box_volume_ratio (d : ℕ) :
    Tendsto (fun n : ℕ => ((box d n).card : ℝ) / ((box d (n + 1)).card : ℝ))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ <|
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => 2 / (2 * (n : ℝ) + 3)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ht.inv_tendsto_atTop.const_mul (2 : ℝ)
  have he : Tendsto (fun n : ℕ => (1 - 2 / (2 * (n : ℝ) + 3)) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow d
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [box_volume]
  push_cast
  rw [← div_pow]
  congr 1
  field_simp
  ring

/-- Each of the `d-1` square orientations through the chosen axis contributes
a lower bound on the conditional mean half-degree beyond the tree term. -/
theorem mean_cycle_lower {d : ℕ} (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (ht : 0 < theta d p) :
    1 + ((d : ℝ) - 1) * Sandpile.Density.g d 4 p * (p : ℝ) ^ 4 ≤ meanHalfDeg d p := by
  let A := 1 + ((d : ℝ) - 1) * Sandpile.Density.g d 4 p * (p : ℝ) ^ 4
  have hlim : Tendsto (fun n : ℕ =>
      ((box d n).card : ℝ) / ((box d (n + 1)).card : ℝ) * A) atTop (𝓝 A) := by
    simpa using (box_volume_ratio d).mul_const A
  refine le_of_tendsto' hlim fun n => ?_
  have h := cycleExpectation_bound hd p hp ht (axis0 hd) (box d n) (box d (n + 1))
    box_subset_succ (fun _ hx s => box_step_mem hx s) (fun _ hx _ hj => box_corner_mem hx hj)
  have hpos : 0 < ((box d (n + 1)).card : ℝ) := by
    rw [box_volume]
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (meanHalfDeg d p)]
  have he : Sandpile.Density.g d 4 p = (1 - (1 - 1 / 4) * (1 - (p : ℝ)) ^ (2 * d))⁻¹ := by
    norm_num [Sandpile.Density.g]
  dsimp only [A]
  rw [he]
  exact le_of_mul_le_mul_right h ht

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
