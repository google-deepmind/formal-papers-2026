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

public import Papers.sandpile_density.FreeDensity
public import Papers.sandpile_density.FreeUpper
public import Papers.sandpile_density.FreePoint

/-!
# Local density of any subsequential weak limit

This argument does not require the shape of the limiting measure.
First, finite capacity and lattice sums imply absolute continuity.
Then the window inequalities apply along the original subsequence
because all box boundaries are null. Differentiating on rational
cubes gives the two almost-everywhere bounds.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Sandpile.Density

namespace SandpileIntegration

variable {d : ℕ}

/-- The local density proposition, without assuming convergence of the
full sequence or identifying the support of the limiting density.
The finite-box estimate applies to real boxes. For the last implication
the vanishing condition is required only on rational cubes. -/
theorem ae_local_density_without_ball (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
    (∀ᶠ n in atTop, IsOdometer ω o n (u n)) → ∀ s : ℕ → ℕ, StrictMono s →
    ∀ μ : Measure (Space d), IsFiniteMeasure μ → HeightSubsequence ω o u s μ →
    ∃ f : Space d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∀ᵐ x ∂volume, f x ≤ percolationProbability d p * upper d p (clusterHalfDegree d p)) ∧
      (∀ a b : Fin d → ℝ, (∀ i, a i < b i) → (0 : Space d) ∉ axisBox a b →
        percolationProbability d p * lower d p (clusterHalfDegree d p) ≤
          μ.real (axisBox a b) / volume.real (axisBox a b) +
          (d : ℝ) * liminf (fun n => untoppledRatio ω o u a b (s n)) atTop) ∧
      (∀ O : Set (Space d), IsOpen O →
        (∀ (a : Fin d → ℚ) (l : ℚ), 0 < l → (0 : Space d) ∉ rationalCube a l →
          rationalCube a l ⊆ O →
          liminf (fun n => untoppledRatio ω o u (fun i => (a i : ℝ))
            (fun i => ((a i + l : ℚ) : ℝ)) (s n)) atTop = 0) →
        ∀ᵐ x ∂volume.restrict O,
          percolationProbability d p * lower d p (clusterHalfDegree d p) ≤ f x) := by
  filter_upwards [ae_subsequence_bounds hd p hpc hp] with ω hw
  intro o ho u hu s hs μ hfin hweak
  obtain ⟨hac, hbox⟩ := hw o ho u hu s hs μ hfin hweak
  have hdif : ∀ᵐ x ∂volume, RationalDifferentiation μ x := ae_cube_ratio hd μ
  have hwidth (a : Fin d → ℚ) {l : ℚ} (hl : 0 < l) (i : Fin d) :
      (a i : ℝ) < ((a i + l : ℚ) : ℝ) := by exact_mod_cast lt_add_of_pos_right (a i) hl
  refine ⟨fun x => (μ.rnDeriv volume x).toReal, (μ.measurable_rnDeriv volume).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, free_density μ hac, ?_,
    (fun a b hab h0 => (hbox a b hab h0).1), ?_⟩
  · exact ae_upper_cube_bound hd μ hdif _ fun a _ hl h0 =>
      (hbox _ _ (hwidth a hl) h0).2
  · intro O hO hz
    refine ae_lower_cube_bound hd μ hdif _ O hO ?_
    intro a l hl h0 hsub
    have hc := (hbox _ _ (hwidth a hl) h0).1
    rw [hz a l hl h0 hsub, mul_zero, add_zero] at hc
    exact hc

end SandpileIntegration

end

end Papers.sandpile_density
