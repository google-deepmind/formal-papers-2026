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

public import Papers.sandpile_density.BallWindow

/-!
# Rational windows inside open sets

Pick a ball contained in the open set, then take a rational side length
smaller than the radius divided by the dimension. A cube of that side
containing the center lies entirely inside the ball.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

/-- A nonempty open region contains a closed cube of positive rational
side length with a rational lower corner. -/
theorem exists_rational_cube {d : ℕ} (hd : 2 ≤ d) {O : Set (Space d)}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ (a : Fin d → ℚ) (l : ℚ), 0 < l ∧
      axisBox (fun i => (a i : ℝ)) (fun i => ((a i + l : ℚ) : ℝ)) ⊆ O := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  obtain ⟨l, hl, hsmall⟩ := exists_rat_btwn (div_pos hε hdpos)
  choose a ha using fun i : Fin d => exists_rat_btwn (sub_lt_self (x i) hl)
  refine ⟨a, l, by exact_mod_cast hl, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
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
    _ = (l : ℝ) * d := by simp [mul_comm]
    _ < ε := (lt_div_iff₀ hdpos).mp hsmall

end SandpileIntegration

end

end Papers.sandpile_density
