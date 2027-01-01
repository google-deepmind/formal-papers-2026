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

public import Papers.sandpile_density.CountTest
public import Papers.sandpile_density.InnerBox

/-!
# Grain sums over a finite observation window

At positive scale the preimage of a compact window contains only
finitely many lattice sites. At zero scale the rescaled lattice
collapses to the origin, which the window excludes. For a stable
configuration the heights are nonnegative and have finite support.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ} {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- The finite window retains precisely the sites of the infinite cluster
whose rescaled positions lie in the prescribed compact set. -/
theorem exists_grain_window (hd : d ≠ 0) (ω : Config d) (o : Site d)
    {J : Set (Space d)} (hJ : IsCompact J) (h0 : (0 : Space d) ∉ J) :
    ∃ U : ℕ → Finset (Site d),
      (∀ n x, x ∈ U n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ J) ∧
      (∀ n, o ∉ U n) := by
  let S (n : ℕ) := {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ J}
  have hf (n : ℕ) : (S n).Finite := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S, scaledPosition, scale_zero hd, h0]
    obtain ⟨T, hT⟩ :=
      exists_test_finset (compact_support_indic hJ) (scale_pos d hn) (toEuclidean o)
    refine T.finite_toSet.subset fun x hx => hT x ?_
    rw [Set.indicator_of_mem (show (scale d n)⁻¹ • (toEuclidean x - toEuclidean o) ∈ J from hx.2)]
    exact one_ne_zero
  refine ⟨fun n => (hf n).toFinset, fun n x => Set.Finite.mem_toFinset (hf n), ?_⟩
  intro n
  simp [S, scaledPosition, h0]

/-- Comparison of arbitrary real tests follows from finite support of the
heights. This allows one test to be an indicator. -/
theorem grain_test_mono (ho : o ∈ infiniteCluster ω) (hu : IsOdometer ω o n u)
    {f g : Space d → ℝ} (h : ∀ X, f X ≤ g X) :
    (n : ℝ)⁻¹ * (∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n u x : ℝ) * f (scaledPosition d o n x)) ≤
      (n : ℝ)⁻¹ * (∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n u x : ℝ) * g (scaledPosition d o n x)) := by
  obtain ⟨S, hS, _, hzero⟩ := hu.exists_finset_heights ho
  have he (φ : Space d → ℝ) :
      (∑ᶠ x ∈ infiniteCluster ω, (heights ω o n u x : ℝ) * φ (scaledPosition d o n x)) =
        ∑ x ∈ S, (heights ω o n u x : ℝ) * φ (scaledPosition d o n x) := by
    refine finsum_mem_eq_sum_of_subset _ ?_ hS
    intro x hx
    by_contra hn
    exact hx.2 (by simp [hzero x hn])
  rw [he f, he g]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h _) (Int.cast_nonneg (hu.heights_nonneg x))) (by positivity)

/-- The indicator test is exactly the total number of grains in the
finite window. Passing to natural heights loses no mass. -/
theorem grain_indicator_sum (hu : IsOdometer ω o n u)
    {J : Set (Space d)} {U : Finset (Site d)}
    (hU : ∀ x, x ∈ U ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ J) :
    (∑ᶠ x ∈ infiniteCluster ω, (heights ω o n u x : ℝ) *
      J.indicator (fun _ => (1 : ℝ)) (scaledPosition d o n x)) =
      ∑ x ∈ U, ((heights ω o n u x).toNat : ℝ) := by
  have hsub : (↑U : Set (Site d)) ⊆ infiniteCluster ω := fun x hx => ((hU x).mp hx).1
  rw [finsum_mem_eq_sum_of_subset _ ?_ hsub]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Set.indicator_of_mem ((hU x).mp hx).2, mul_one, ← Int.cast_natCast,
      Int.toNat_of_nonneg (hu.heights_nonneg x)]
  · intro x hx
    refine (hU x).mpr ⟨hx.1, ?_⟩
    by_contra hn
    exact hx.2 (by simp [Set.indicator_of_notMem hn])

end SandpileIntegration

end

end Papers.sandpile_density
