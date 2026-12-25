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

public import Papers.sandpile_density.PortClusterProof

/-!
# Density bounds from partially toppled windows

The two finite inequalities have different error terms. The unused
capacity counts a deficit even at an untoppled attachment. An excess
can be lost there, at a cost of at most `d` per untoppled site. After
normalization it suffices that the density of such sites tends to zero.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Filter Topology

variable {d : ℕ}

/-- Limits of the two attachment estimates for a general window.
The untoppled fraction need only be bounded above, as it is whenever
the total site count per unit volume converges. -/
private theorem window_intensity_limits (hd : 2 ≤ d) (p : unitInterval)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (v height capacity edge untopped gainLoss gainSaved : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hbounds : ∀ᶠ n in atTop, height n + gainSaved n ≤ capacity n ∧
      edge n + gainLoss n ≤ height n + (d : ℝ) * untopped n)
    (hh : Tendsto (fun n => height n / v n) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => capacity n / v n) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (hb : Tendsto (fun n => edge n / v n) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * m)))
    (hz : IsBoundedUnder (· ≤ ·) atTop (fun n => untopped n / v n))
    (hl : Tendsto (fun n => gainLoss n / v n) atTop
      (𝓝 (leafIntensity d p + (2 * cornerIntensity d p + interiorIntensity d p))))
    (hs : Tendsto (fun n => gainSaved n / v n) atTop
      (𝓝 (bareIntensity d p + (cornerIntensity d p + 2 * interiorIntensity d p)))) :
    m + leafIntensity d p / escape p (0 : Vertex d) ∅ +
      (2 * cornerIntensity d p + interiorIntensity d p) / escape p (0 : Vertex d) ∅ ≤
        (ρ + (d : ℝ) * liminf (fun n => untopped n / v n) atTop) / escape p (0 : Vertex d) ∅ ∧
    ρ / escape p (0 : Vertex d) ∅ ≤ 2 * m - 1 - bareIntensity d p / escape p (0 : Vertex d) ∅ -
      (cornerIntensity d p + 2 * interiorIntensity d p) / escape p (0 : Vertex d) ∅ := by
  constructor
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hlim := ((hb.add hl).sub hh).div_const (d : ℝ)
    have hlo := liminf_le_liminf (by
      filter_upwards [hv, hbounds] with n hn hw
      apply (div_le_iff₀ hd').mpr
      rw [← add_div, ← sub_div, mul_comm _ (d : ℝ), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hw.2]) hn.le)
      hlim.isBoundedUnder_ge hz.isCoboundedUnder_ge
    rw [hlim.liminf_eq] at hlo
    rw [add_assoc, ← add_div, le_div_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne']
    linarith only [(div_le_iff₀ hd').mp hlo]
  · have hhi := le_of_tendsto_of_tendsto (hh.add hs) hk (by
      filter_upwards [hv, hbounds] with n hn hw
      rw [← add_div]
      exact div_le_div_of_nonneg_right hw.1 hn.le)
    rw [← sub_add_eq_sub_sub, ← add_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hθ]
    linarith only [hhi]

/-- The lower estimate uses only the leaf and ladder intensities. -/
private theorem lower_of_window_intensities (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅) {m density : ℝ}
    (low : m + leafIntensity d p / escape p (0 : Vertex d) ∅ +
      (2 * cornerIntensity d p + interiorIntensity d p) / escape p (0 : Vertex d) ∅ ≤ density) :
    lower d p m ≤ density := by
  obtain ⟨_, hl, hci, _, hl', hc, hi⟩ := orientation_bounds hd p hp hp'
  have hb : alpha d p * B d p ≤ leafIntensity d p / escape p (0 : Vertex d) ∅ :=
    better ((le_div_iff₀ hθ).mpr ((mul_comm _ _).trans_le hl))
      ((le_div_iff₀ hθ).mpr ((mul_comm _ _).trans_le hl'))
  have hw : g d 8 p * C d p ≤
      (2 * cornerIntensity d p + interiorIntensity d p) / escape p (0 : Vertex d) ∅ := by
    apply (le_div_iff₀ hθ).mpr
    have hc0 := cornerIntensity_nonneg d p
    linarith only [hci, hc0, mul_nonneg hp.le hc0]
  have hr : 4 * (1 + 2 / (1 - (p : ℝ))) * beta d p * C d p ≤
      (2 * cornerIntensity d p + interiorIntensity d p) / escape p (0 : Vertex d) ∅ := by
    apply (le_div_iff₀ hθ).mpr
    rw [div_eq_mul_inv] at hc ⊢
    linarith only [hc, hi]
  unfold lower
  linarith only [hb, better hw hr, low]

/-- Local density bounds with the exact correction for untoppled sites.
The upper estimate does not depend on the untoppled fraction. -/
theorem local_of_window_limits (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (v height capacity edge untopped gainLoss gainSaved : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hbounds : ∀ᶠ n in atTop, height n + gainSaved n ≤ capacity n ∧
      edge n + gainLoss n ≤ height n + (d : ℝ) * untopped n)
    (hh : Tendsto (fun n => height n / v n) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => capacity n / v n) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (hb : Tendsto (fun n => edge n / v n) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * m)))
    (hz : IsBoundedUnder (· ≤ ·) atTop (fun n => untopped n / v n))
    (hl : Tendsto (fun n => gainLoss n / v n) atTop
      (𝓝 (leafIntensity d p + (2 * cornerIntensity d p + interiorIntensity d p))))
    (hs : Tendsto (fun n => gainSaved n / v n) atTop
      (𝓝 (bareIntensity d p + (cornerIntensity d p + 2 * interiorIntensity d p)))) :
    escape p (0 : Vertex d) ∅ * lower d p m ≤
      ρ + (d : ℝ) * liminf (fun n => untopped n / v n) atTop ∧
    ρ ≤ escape p (0 : Vertex d) ∅ * upper d p m := by
  obtain ⟨lo, hi⟩ := window_intensity_limits hd p hθ v height capacity edge untopped
    gainLoss gainSaved hv hbounds hh hk hb hz hl hs
  rw [mul_comm _ (lower d p m), mul_comm _ (upper d p m), ← le_div_iff₀ hθ, ← div_le_iff₀ hθ]
  exact ⟨lower_of_window_intensities hd p hp hp' hθ lo,
    upper_of_intensities hd p hp hp' hθ hi⟩

/-- Pass the finite-window inequalities to the limit. The rates of the
two gains are counted per unit of ambient volume. Division by the
probability of belonging to the infinite cluster gives the bounds for
the mean density on that cluster. -/
theorem sharp_of_window_limits (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (v height capacity edge untopped gainLoss gainSaved : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hbounds : ∀ᶠ n in atTop, height n + gainSaved n ≤ capacity n ∧
      edge n + gainLoss n ≤ height n + (d : ℝ) * untopped n)
    (hh : Tendsto (fun n => height n / v n) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => capacity n / v n) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (hb : Tendsto (fun n => edge n / v n) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * m)))
    (hz : Tendsto (fun n => untopped n / v n) atTop (𝓝 0))
    (hl : Tendsto (fun n => gainLoss n / v n) atTop
      (𝓝 (leafIntensity d p + (2 * cornerIntensity d p + interiorIntensity d p))))
    (hs : Tendsto (fun n => gainSaved n / v n) atTop
      (𝓝 (bareIntensity d p + (cornerIntensity d p + 2 * interiorIntensity d p)))) :
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ ρ / escape p (0 : Vertex d) ∅ ∧
    ρ / escape p (0 : Vertex d) ∅ ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p := by
  obtain ⟨lo, hi⟩ := window_intensity_limits hd p hθ v height capacity edge untopped
    gainLoss gainSaved hv hbounds hh hk hb hz.isBoundedUnder_le hl hs
  rw [hz.liminf_eq, mul_zero, add_zero] at lo
  exact sharp_of_intensities hd p hp hp' hθ lo hi

end Sandpile.Density.Shell

end

end Papers.sandpile_density
