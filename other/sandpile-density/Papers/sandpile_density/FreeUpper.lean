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

public import Papers.sandpile_density.LocalPoint

/-!
# Transferring estimates on rational cubes to a density

At a point of differentiation, use rational cubes shrinking to that point.
For a lower estimate on an open set they eventually stay inside that set.
In either estimate the cubes eventually avoid the origin, except at the
origin itself, a Lebesgue-null exception.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

/-- A sequence of rational cubes recovers the Radon–Nikodym derivative. -/
def RationalDifferentiation (μ : Measure (Space d)) (x : Space d) : Prop :=
  ∃ (a : ℕ → Fin d → ℚ) (l : ℕ → ℚ), (∀ n, 0 < l n) ∧
    (∀ O : Set (Space d), IsOpen O → x ∈ O → ∀ᶠ n in atTop, rationalCube (a n) (l n) ⊆ O) ∧
    Tendsto (fun n => μ.real (rationalCube (a n) (l n)) /
      volume.real (rationalCube (a n) (l n))) atTop (𝓝 ((μ.rnDeriv volume x).toReal))

private theorem away_zero (hd : 2 ≤ d) :
    ∀ᵐ x ∂(volume : Measure (Space d)), x ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  rw [ae_iff]
  simp

/-- The upper estimate uses all cubes off the pole. -/
theorem ae_upper_cube_bound (hd : 2 ≤ d) (μ : Measure (Space d))
    (h : ∀ᵐ x ∂volume, RationalDifferentiation μ x) (U : ℝ)
    (hu : ∀ (a : Fin d → ℚ) (l : ℚ), 0 < l → (0 : Space d) ∉ rationalCube a l →
      μ.real (rationalCube a l) / volume.real (rationalCube a l) ≤ U) :
    ∀ᵐ x ∂volume, (μ.rnDeriv volume x).toReal ≤ U := by
  filter_upwards [h, away_zero hd] with x hx hzero
  obtain ⟨a, l, hl, hsub, ht⟩ := hx
  refine le_of_tendsto ht ?_
  filter_upwards [hsub {0}ᶜ isClosed_singleton.isOpen_compl hzero] with n hn
  exact hu (a n) (l n) (hl n) (fun hz => hn hz rfl)

/-- The lower estimate is local to the specified open region. -/
theorem ae_lower_cube_bound (hd : 2 ≤ d) (μ : Measure (Space d))
    (h : ∀ᵐ x ∂volume, RationalDifferentiation μ x) (L : ℝ) (O : Set (Space d)) (hO : IsOpen O)
    (hlo : ∀ (a : Fin d → ℚ) (l : ℚ), 0 < l → (0 : Space d) ∉ rationalCube a l →
      rationalCube a l ⊆ O → L ≤ μ.real (rationalCube a l) / volume.real (rationalCube a l)) :
    ∀ᵐ x ∂volume.restrict O, L ≤ (μ.rnDeriv volume x).toReal := by
  rw [ae_restrict_iff' hO.measurableSet]
  filter_upwards [h, away_zero hd] with x hx hzero hxO
  obtain ⟨a, l, hl, hsub, ht⟩ := hx
  refine ge_of_tendsto ht ?_
  filter_upwards [hsub {0}ᶜ isClosed_singleton.isOpen_compl hzero, hsub O hO hxO] with n hn hw
  exact hlo (a n) (l n) (hl n) (fun hz => hn hz rfl) hw

end SandpileIntegration

end

end Papers.sandpile_density
