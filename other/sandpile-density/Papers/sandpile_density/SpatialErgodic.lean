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
public import Papers.sandpile_density.Foundations.PercolationErgodic

/-!
# Averaging translated percolation observables

First average the observable over a fixed lattice cube. The resulting
local average differs from the mean by a quantity whose expectation
tends to zero as the averaging cube grows. The error itself is a stationary
field, so the ergodic theorem also controls its sum over a large cube.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Finset

namespace SandpileIntegration

variable {d : ℕ}

theorem abs_cube_average_le {F : Config d → ℝ} {M : ℝ} (hM : ∀ ω, |F ω| ≤ M)
    (N : ℕ) (ω : Config d) : |cubeAverage F N ω| ≤ M := by
  have hc := card_siteCube_pos (d := d) N
  rw [cubeAverage, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := siteCube N) fun x _ => hM (shiftConfig x ω))

/-- The expected absolute discrepancy of a bounded spatial average vanishes. -/
theorem tendsto_mean_cube_error (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) :
    Tendsto (fun m => ∫ ω, |cubeAverage F m ω - ∫ η, F η ∂percolation d p|
      ∂percolation d p) atTop (𝓝 0) := by
  let μ := percolation d p
  let a := ∫ η, F η ∂μ
  have hI : Integrable F μ := Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM ω)
  have he := ae_tendsto_cubeAverage p hI
  have h : Tendsto (fun m => ∫ ω, |cubeAverage F m ω - a| ∂μ) atTop
      (𝓝 (∫ _ : Config d, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M + |a|)
      (fun m => (continuous_abs.measurable.comp
        ((measurable_cubeAverage hF m).sub measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun m => Eventually.of_forall fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add_left (abs_cube_average_le hM m ω) _)
    · filter_upwards [he] with ω hω
      change Tendsto (fun N => cubeAverage F N ω) atTop (𝓝 a) at hω
      simpa only [sub_self, abs_zero] using (hω.sub_const a).abs
  simpa only [integral_zero] using h

/-- Apply cube ergodicity simultaneously to the errors at all fixed scales. -/
theorem ae_cube_error (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) {M : ℝ} (hM : ∀ ω, |F ω| ≤ M) :
    ∀ᵐ ω ∂percolation d p, ∀ m : ℕ,
      Tendsto (fun N : ℕ => ((siteCube (d := d) N).card : ℝ)⁻¹ *
        ∑ x ∈ siteCube N, |cubeAverage F m (shiftConfig x ω) - ∫ η, F η ∂percolation d p|)
        atTop (𝓝 (∫ ω, |cubeAverage F m ω - ∫ η, F η ∂percolation d p| ∂percolation d p)) := by
  refine ae_all_iff.mpr fun m => ae_tendsto_cubeAverage p
    (F := fun ω => |cubeAverage F m ω - ∫ η, F η ∂percolation d p|) ?_
  refine Integrable.mono' (integrable_const (M + |∫ η, F η ∂percolation d p|))
    (continuous_abs.measurable.comp
        ((measurable_cubeAverage hF m).sub measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add_left (abs_cube_average_le hM m ω) _)

/-- The reference lattice has triadic density one. -/
theorem full_lattice_density : HasTriadicDensity (Set.univ : Set (Site d)) 1 := by
  intro K η hη
  refine Eventually.of_forall fun m k _ => ?_
  rw [ncard_inter_triadicCube_eq_sum]
  simp only [Set.indicator_univ, Pi.one_apply, sum_const, nsmul_eq_mul,
    card_triadicCubeFinset, Nat.cast_pow, Nat.cast_ofNat, mul_one,
    div_self (by positivity : (3 : ℝ) ^ (d * m) ≠ 0),
    sub_self, abs_zero, hη.le]

/-- Every compactly supported test can be restricted to a finite lattice set
independent of the weights. -/
theorem exists_test_finset {φ : Space d → ℝ} (hφs : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (c : Space d) :
    ∃ S : Finset (Site d), ∀ x : Site d, φ (s⁻¹ • (toEuclidean x - c)) ≠ 0 → x ∈ S := by
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  refine ⟨(finite_setOf_norm_toEuclidean_sub_le c (s * R)).toFinset, fun x hx => ?_⟩
  have hn := Metric.mem_closedBall.mp (hR (subset_tsupport φ hx))
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    inv_mul_le_iff₀ hs] at hn
  exact (Set.Finite.mem_toFinset _).mpr hn

end SandpileIntegration

end

end Papers.sandpile_density
