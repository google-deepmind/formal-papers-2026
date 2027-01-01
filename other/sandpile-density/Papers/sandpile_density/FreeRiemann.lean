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
public import Papers.sandpile_density.Foundations.SandpileOneStep

/-!
# Domination of subsequential grain limits

A stable site holds fewer grains than its degree. For a nonnegative test
we can thus bound the height pairing by twice the dimension times the
unweighted lattice pairing. Full lattice density gives the Riemann sum
limit for the latter.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- At scale `n^(1/d)`, the full-lattice pairing converges to the
Lebesgue integral for every fixed source. -/
theorem tendsto_full_lattice_test {d : ℕ} (hd : d ≠ 0) (o : Site d)
    {φ : Space d → ℝ} (hc : Continuous φ) (hφ : HasCompactSupport φ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ᶠ x : Site d, φ (scaledPosition d o n x)) atTop (𝓝 (∫ x, φ x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ht := tendsto_scale_atTop hd
  filter_upwards [ht.eventually_ge_atTop ‖toEuclidean o‖,
    ht.eventually (full_lattice_density.eventually_abs_finsum_sub_integral_le
      hc hφ 1 (half_pos hε))] with n hn hm
  have h := hm (toEuclidean o) (by rwa [one_mul])
  simp only [finsum_mem_def, Set.indicator_univ, one_mul] at h
  rw [Real.rpow_neg (scale_nonneg d n), scale_rpow hd] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)

/-- Stable heights give a pointwise upper bound on the pairing. Only sites
in the finite height support contribute to the first sum. -/
theorem free_grain_pairing_le {d : ℕ} {ω : Config d} {o : Site d} {n : ℕ}
    {u : Site d → ℕ} (ho : o ∈ infiniteCluster ω) (hn : 0 < n) (hu : IsOdometer ω o n u)
    {φ : Space d → ℝ} (hφ : HasCompactSupport φ) (hnn : ∀ x, 0 ≤ φ x) :
    (n : ℝ)⁻¹ * (∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n u x : ℝ) * φ (scaledPosition d o n x)) ≤
      (2 * (d : ℝ)) * ((n : ℝ)⁻¹ * ∑ᶠ x : Site d, φ (scaledPosition d o n x)) := by
  obtain ⟨S, hS, _, hzero⟩ := hu.exists_finset_heights ho
  obtain ⟨T, hT⟩ := exists_test_finset hφ (scale_pos d hn) (toEuclidean o)
  have htest : Function.support (fun x => φ (scaledPosition d o n x)) ⊆
      (↑(S ∪ T) : Set (Site d)) := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inr (hT x hx))
  rw [finsum_mem_eq_sum_of_subset _ ?_ hS, finsum_eq_finsetSum_of_support_subset _ htest,
    mul_left_comm (2 * (d : ℝ)) _]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ ∑ x ∈ S, (2 * (d : ℝ)) * φ (scaledPosition d o n x) := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hnn _)
        have hdeg : (degree ω x : ℝ) ≤ 2 * d := by exact_mod_cast degree_le ω x
        exact le_trans (by exact_mod_cast (hu.heights_lt_degree (hS hx)).le) hdeg
      _ ≤ ∑ x ∈ S ∪ T, (2 * (d : ℝ)) * φ (scaledPosition d o n x) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => mul_nonneg (by positivity) (hnn _))
      _ = _ := by rw [Finset.mul_sum]
  · intro x hx
    by_contra he
    exact hx.2 (by simp [hzero x he])

/-- Every weak subsequential limit of stable height measures is bounded
above by `2d` times Lebesgue measure on nonnegative compactly supported tests. -/
theorem free_test_domination {d : ℕ} (hd : 2 ≤ d) {ω : Config d} {o : Site d}
    {u : ℕ → Site d → ℕ} (ho : o ∈ infiniteCluster ω)
    (hu : ∀ᶠ n in atTop, IsOdometer ω o n (u n)) {s : ℕ → ℕ} (hs : StrictMono s)
    (μ : Measure (Space d))
    (hμ : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n => (s n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o (s n) (u (s n)) x : ℝ) * φ (scaledPosition d o (s n) x))
        atTop (𝓝 (∫ x, φ x ∂μ)))
    (φ : Space d →ᵇ ℝ) (hφ : HasCompactSupport (⇑φ)) (hnn : ∀ x, 0 ≤ φ x) :
    (∫ x, φ x ∂μ) ≤ (2 * (d : ℝ)) * ∫ x, φ x := by
  have ht := (tendsto_full_lattice_test (by omega : d ≠ 0) o φ.continuous hφ).comp hs.tendsto_atTop
  refine le_of_tendsto_of_tendsto (hμ φ) (ht.const_mul (2 * (d : ℝ))) ?_
  filter_upwards [hs.tendsto_atTop.eventually hu,
    hs.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn hpos
  exact free_grain_pairing_le ho hpos hn hφ hnn

end SandpileIntegration

end

end Papers.sandpile_density
