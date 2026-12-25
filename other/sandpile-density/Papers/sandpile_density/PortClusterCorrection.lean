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

public import Papers.sandpile_density.PortClusterLimits
public import Papers.sandpile_density.PortClusterUnion
public import Papers.sandpile_density.PortClusterLower
public import Papers.sandpile_density.PortClusterVolume

/-!
# Explicit bounds on the conditional mean degree

Only positivity of the probability of percolation at the origin is needed
for these bounds. They make no assumption on a sandpile or a limiting ball.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Sandpile.Density

variable {d : ℕ}

/-- Two lower estimates for half the conditional mean degree.
The first counts open squares and the second counts viable first steps. -/
noncomputable def lowerMean (d : ℕ) (p : ℝ) : ℝ :=
  max (1 + ((d : ℝ) - 1) * g d 4 p * p^4)
    ((d : ℝ) * p / (1 - (1 - p)^(2*d)))

/-- The probability that all edge-disjoint detours fail enters the upper estimate. -/
noncomputable def upperMean (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) * p + (d : ℝ) * (1 - p) * detourFailure d p /
    (1 + (2 * (d : ℝ) - 1) * detourFailure d p)

/-- The three inequalities of the mean-degree estimate for the unordered model. -/
theorem degree_bounds (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ht : 0 < Shell.escape p (0 : Site d) ∅) :
    lowerMean d p ≤ shellMeanHalfDeg d p ∧
    shellMeanHalfDeg d p ≤ upperMean d p ∧
    upperMean d p ≤ (d : ℝ) * p + (1 - (p : ℝ)) / 2 := by
  rw [← theta_eq_escape] at ht
  rw [← meanHalfDeg_eq_shell]
  exact ⟨max_le (mean_cycle_lower hd p hp ht)
      (mean_lower (d := d) (by omega) hp hp1 ht), mean_upper hd hp.le hp1.le ht⟩

/-- Eliminate the conditional mean from any density estimate of the sharp form. -/
theorem density_without_degree (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ht : 0 < Shell.escape p (0 : Site d) ∅) {ρ : ℝ}
    (hlo : lower d p (shellMeanHalfDeg d p) ≤ ρ)
    (hhi : ρ ≤ upper d p (shellMeanHalfDeg d p)) :
    lower d p (lowerMean d p) ≤ ρ ∧
    ρ ≤ upper d p (upperMean d p) := by
  obtain ⟨h₁, h₂, _⟩ := degree_bounds hd p hp hp1 ht
  constructor
  · unfold lower at hlo ⊢
    linarith only [hlo, h₁]
  · unfold upper at hhi ⊢
    linarith only [hhi, h₂]

private theorem g_ge_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 1 ≤ k) : 1 ≤ g d k p := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have hw : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hkp).mpr hk')
  have hf := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1 (n := 2*d)) hw
  have hu : 0 < 1 - (1 - 1 / (k : ℝ)) * (1 - p) ^ (2*d) := by
    linarith only [hf, one_div_pos.mpr hkp]
  rw [g, ← one_div, le_div_iff₀ hu]
  linarith only [mul_nonneg hw (pow_nonneg hq.le (2*d))]

/-- The simpler bounds obtained by dropping all improvements of the exit factors. -/
theorem elementary_bounds (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ht : 0 < Shell.escape p (0 : Site d) ∅) {ρ : ℝ}
    (hlo : lower d p (shellMeanHalfDeg d p) ≤ ρ)
    (hhi : ρ ≤ upper d p (shellMeanHalfDeg d p)) :
    shellMeanHalfDeg d p + B d p + C d p ≤ ρ ∧
    ρ ≤ 2 * shellMeanHalfDeg d p - 1 - A d p - C d p ∧
    2 * shellMeanHalfDeg d p - 1 - A d p - C d p ≤
      (2 * (d : ℝ) - 1) * p - A d p - C d p := by
  have hq := sub_pos.mpr hp1
  have hdp : 0 ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha : 1 ≤ alpha d p :=
    (g_ge_one hp hp1 (by decide : 1 ≤ 4)).trans (le_max_left _ _)
  have hc : 1 ≤ g d 8 p := g_ge_one hp hp1 (by decide)
  have hw : (1 : ℝ) ≤ min 2 (1 - (p : ℝ))⁻¹ := by
    rw [← one_div]
    exact le_min (by norm_num) ((le_div_iff₀ hq).mpr (by linarith))
  have hcw := one_le_mul_of_one_le_of_one_le hw hc
  have hA : 0 ≤ A d p := by unfold A; positivity
  have hB : 0 ≤ B d p := by unfold B; positivity
  have hC : 0 ≤ C d p := by unfold C; positivity
  have hub := (degree_bounds hd p hp hp1 ht).2
  refine ⟨?_, ?_, ?_⟩
  · unfold lower at hlo
    exact (add_le_add (add_le_add le_rfl (le_mul_of_one_le_left hB ha))
      (le_mul_of_one_le_left hC (hc.trans (le_max_left _ _)))).trans hlo
  · unfold upper at hhi
    exact hhi.trans (sub_le_sub (sub_le_sub le_rfl (le_mul_of_one_le_left hA ha))
      (le_mul_of_one_le_left hC (hcw.trans (le_max_left _ _))))
  · linarith only [hub.1, hub.2]

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
