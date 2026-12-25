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

public import Papers.sandpile_density.SpatialErgodic

/-!
# From a weighted lattice sum to a count

A compact window contains only finitely many scaled lattice sites. Thus
pointwise comparison of tests passes to weighted sums with nonnegative
weights, and a pair of indicators counts exactly the sites in the window
where the translated event occurs.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Filter Topology MeasureTheory Finset

namespace SandpileIntegration

/-- An indicator has compact support whenever the window is compact. -/
theorem compact_support_indic {d : ℕ} {J : Set (Space d)} (hJ : IsCompact J) :
    HasCompactSupport (J.indicator (fun _ => (1 : ℝ))) :=
  HasCompactSupport.intro hJ fun _ h => Set.indicator_of_notMem h _

/-- The two tests can have different supports. Restrict both sums to the
union of the corresponding finite lattice sets. -/
theorem nonneg_test_mono {d : ℕ} (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x)
    {φ ψ : Space d → ℝ} (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ)
    (h : ∀ x, φ x ≤ ψ x) {s : ℝ} (hs : 0 < s) (c : Space d) :
    s ^ (-(d : ℝ)) * (∑ᶠ x, f x * φ (s⁻¹ • (toEuclidean x - c))) ≤
      s ^ (-(d : ℝ)) * (∑ᶠ x, f x * ψ (s⁻¹ • (toEuclidean x - c))) := by
  obtain ⟨S, hS⟩ := exists_test_finset hφ hs c
  obtain ⟨T, hT⟩ := exists_test_finset hψ hs c
  have h₁ : Function.support (fun x => f x * φ (s⁻¹ • (toEuclidean x - c))) ⊆
      (↑(S ∪ T) : Set (Site d)) := by
    intro x hx
    exact mem_union.mpr (Or.inl (hS x (right_ne_zero_of_mul hx)))
  have h₂ : Function.support (fun x => f x * ψ (s⁻¹ • (toEuclidean x - c))) ⊆
      (↑(S ∪ T) : Set (Site d)) := by
    intro x hx
    exact mem_union.mpr (Or.inr (hT x (right_ne_zero_of_mul hx)))
  rw [finsum_eq_finsetSum_of_support_subset _ h₁, finsum_eq_finsetSum_of_support_subset _ h₂]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h _) (hf x)) (by positivity)

/-- The event at a site may depend on the entire translated configuration. -/
theorem event_count_test {d : ℕ} (A : Set (Config d)) (ω : Config d)
    {J : Set (Space d)} (hJ : IsCompact J) {s : ℝ} (hs : 0 < s) (c : Space d) :
    (∑ᶠ x : Site d, A.indicator (fun _ => (1 : ℝ)) (shiftConfig x ω) *
      J.indicator (fun _ => (1 : ℝ)) (s⁻¹ • (toEuclidean x - c))) =
      ({x : Site d | shiftConfig x ω ∈ A ∧ s⁻¹ • (toEuclidean x - c) ∈ J}.ncard : ℝ) := by
  let S := {x : Site d | shiftConfig x ω ∈ A ∧ s⁻¹ • (toEuclidean x - c) ∈ J}
  obtain ⟨T, hT⟩ := exists_test_finset (compact_support_indic hJ) hs c
  have hS : S.Finite := by
    refine T.finite_toSet.subset fun x hx => hT x ?_
    rw [Set.indicator_of_mem hx.2]
    exact one_ne_zero
  have hsub : Function.support (fun x => A.indicator (fun _ => (1 : ℝ)) (shiftConfig x ω) *
      J.indicator (fun _ => (1 : ℝ)) (s⁻¹ • (toEuclidean x - c))) ⊆
      (↑hS.toFinset : Set (Site d)) := by
    intro x hx
    refine (Set.Finite.mem_toFinset hS).mpr ⟨?_, ?_⟩
    · by_contra h
      exact hx (by simp [Set.indicator_of_notMem h])
    · by_contra h
      exact hx (by simp [Set.indicator_of_notMem h])
  rw [finsum_eq_finsetSum_of_support_subset _ hsub, Set.ncard_eq_toFinset_card S hS]
  calc
    _ = ∑ _x ∈ hS.toFinset, (1 : ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      have hy := (Set.Finite.mem_toFinset hS).mp hx
      rw [Set.indicator_of_mem hy.1, Set.indicator_of_mem hy.2, one_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

end SandpileIntegration

end

end Papers.sandpile_density
