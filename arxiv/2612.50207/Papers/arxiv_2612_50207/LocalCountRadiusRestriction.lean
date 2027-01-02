/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeDyadicGrid
import Mathlib.Tactic

/-! # Schur counts on a smaller radius interval -/

@[expose] public section
namespace Papers.arxiv_2612_50207.EdgeRadiusGrid

/-- A dyadic count bound extends to every intermediate radius. The next grid
radius is at most twice as large, so a factor four suffices in the leading
term. The additive error is unchanged. -/
theorem count_le_of_dyadic {η R₀ K E R : ℝ} (G : EdgeRadiusGrid η R₀ 2)
    (n : ℕ) (f : ℝ → ℝ) (hf : Monotone f) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hcount : ∀ j, f (G.radius j) ≤ K*n*(G.radius j*Real.sqrt (G.radius j))+E)
    (hlo : η ≤ R) (hhi : R ≤ R₀) : f R ≤ (4*K)*n*(R*Real.sqrt R)+E := by
  have hR := hη.trans hlo
  obtain ⟨j, hj, hcap⟩ := G.cover hR hlo hhi
  have hs : Real.sqrt (G.radius j) ≤ 2*Real.sqrt R := by
    calc
      Real.sqrt (G.radius j) ≤ Real.sqrt (2*R) := Real.sqrt_le_sqrt hcap
      _ = Real.sqrt 2 * Real.sqrt R := Real.sqrt_mul (by norm_num) _
      _ ≤ 2*Real.sqrt R := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hsize := mul_le_mul hcap hs (Real.sqrt_nonneg _) (by positivity)
  calc
    f R ≤ f (G.radius j) := hf hj
    _ ≤ _ := hcount j
    _ ≤ (K*n)*((2*R)*(2*Real.sqrt R))+E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hsize (mul_nonneg hK (Nat.cast_nonneg _))) E
    _ = _ := by ring

end Papers.arxiv_2612_50207.EdgeRadiusGrid
