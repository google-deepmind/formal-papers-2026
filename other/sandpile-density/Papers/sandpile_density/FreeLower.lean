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
# Rational cubes with a uniform inner ball

Choose the lower endpoint in each coordinate between three quarters
and one quarter of a side below the chosen point. The point need not
have rational coordinates. All the cubes contain a fixed fraction of
their enclosing ball, uniformly along the sequence.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

theorem rational_cube_between {d : ℕ} (_hd : 2 ≤ d) (x : Space d) (l : ℚ) (hl : 0 < l) :
    ∃ a : Fin d → ℚ, Metric.closedBall x ((l : ℝ) / 4) ⊆ rationalCube a l ∧
      rationalCube a l ⊆ Metric.closedBall x ((d : ℝ) * (l : ℝ)) := by
  have hp : (0 : ℝ) < l := by exact_mod_cast hl
  choose a ha using fun i : Fin d =>
    exists_rat_btwn (show x i - 3 * (l : ℝ) / 4 < x i - (l : ℝ) / 4 by linarith)
  refine ⟨a, ?_, ?_⟩
  · intro y hy i
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hc := (PiLp.norm_apply_le (y - x) i).trans hy
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at hc
    simp only [Rat.cast_add]
    constructor <;> linarith [hc.1, hc.2, (ha i).1, (ha i).2]
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hcoord (i : Fin d) : |(y - x) i| ≤ (l : ℝ) := by
      have hi := hy i
      simp only [Rat.cast_add] at hi
      rw [PiLp.sub_apply, abs_le]
      constructor <;> linarith [(ha i).1, (ha i).2, hi.1, hi.2]
    calc
      ‖y - x‖ ≤ ∑ i, |(y - x) i| := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
        simp only [Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
      _ ≤ ∑ _ : Fin d, (l : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (d : ℝ) * (l : ℝ) := by simp

theorem rational_cube_sequence {d : ℕ} (hd : 2 ≤ d) (x : Space d) :
    ∃ (a : ℕ → Fin d → ℚ) (l : ℕ → ℚ), (∀ n, 0 < l n) ∧
    Tendsto (fun n => (l n : ℝ)) atTop (𝓝 0) ∧
    (∀ n, Metric.closedBall x ((l n : ℝ) / 4) ⊆ rationalCube (a n) (l n)) ∧
    (∀ n, rationalCube (a n) (l n) ⊆ Metric.closedBall x ((d : ℝ) * (l n : ℝ))) := by
  let l (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
  have hl (n : ℕ) : 0 < l n := by unfold l; positivity
  choose a ha using fun n => rational_cube_between hd x (l n) (hl n)
  refine ⟨a, l, hl, ?_, fun n => (ha n).1, fun n => (ha n).2⟩
  simpa only [l, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end SandpileIntegration

end

end Papers.sandpile_density
