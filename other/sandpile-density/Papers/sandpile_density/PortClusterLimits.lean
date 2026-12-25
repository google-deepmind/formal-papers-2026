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

public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.PortClusterExpansion

/-!
# High-density limits for the unordered Bernoulli lattice

The two models use different types for the Bernoulli parameter. For a real
argument tending to one from below the clipping convention agrees with the
argument eventually. The resulting limits hold for the same unordered bonds
that index the exit events.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Asymptotics Sandpile.Density

/-- View the clipped real parameter in the unit interval. -/
noncomputable def asProbability (p : ℝ) : unitInterval :=
  ⟨clampUnit p, clampUnit_nonneg p, clampUnit_le_one p⟩

theorem asProbability_val {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (asProbability p : ℝ) = p :=
  clampUnit_eq_self hp hp1

theorem asProbability_eventually :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), (asProbability p : ℝ) = p := by
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
  exact asProbability_val hp.1.le hp.2.le

theorem theta_limit {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (theta d) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hpow (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun p : ℝ => (1 - p) ^ k) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow hk] using hq.pow k
  have hr := (theta_expansion hd).trans_tendsto (hpow _ (by omega))
  have ha : Tendsto (thetaApprox d) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    unfold thetaApprox
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hpow (2*d) (by omega))).sub
        ((hp.const_mul (2 * (d : ℝ))).mul (hpow (4*d-2) (by omega)))
  simpa only [sub_add_cancel, zero_add] using hr.add ha

theorem escape_limit {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => Shell.escape (asProbability p) (0 : Site d) ∅)
      (𝓝[<] 1) (𝓝 1) := by
  refine (theta_limit hd).congr' ?_
  filter_upwards [asProbability_eventually] with p hp
  rw [← theta_eq_escape, hp]

/-- The conditional degree expansion on the unordered lattice. -/
theorem shell_half_degree_expansion {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ => shellMeanHalfDeg d (asProbability p) -
      ((d : ℝ) * p + (d : ℝ) * p * (1 - p) ^ (2*d) +
        (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) * (1 - p) ^ (4*d-2)))
      =O[𝓝[<] (1 : ℝ)] (fun p : ℝ => (1 - p) ^ (6*d-4)) := by
  refine (mean_half_degree_expansion hd).congr' ?_ EventuallyEq.rfl
  filter_upwards [asProbability_eventually] with p hp
  rw [← meanHalfDeg_eq_shell, hp]

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
