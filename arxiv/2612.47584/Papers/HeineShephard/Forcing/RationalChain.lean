/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.Polygons

/-!
# Rational stationary data on an open phase
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open Real Finset

variable {n : ℕ} {u : Vertices} {r : ℚ} {θ : ℝ}

private theorem coefficients (hp : Path n u) (hs : Stationary n r u)
    (hr : rate θ = r) (j : ℕ) (hj : j ≤ n) :
    ∃ a b : ℚ, u j = a * u 1 + b ∧ sin (j * θ) = a * sin θ := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨0, 0, by simp [hp.start], by simp⟩
  | one => exact ⟨1, 0, by simp, by simp⟩
  | more j ih ih' =>
    obtain ⟨a, b, hu, he⟩ := ih (by omega)
    obtain ⟨a', b', hu', he'⟩ := ih' (by omega)
    refine ⟨2 * (1 - r) * a' - a, 2 * (1 - r) * b' - b + r, ?_, ?_⟩
    · have h := hs j (by omega)
      unfold step at h
      rw [hu, hu'] at h
      push_cast
      linear_combination -h
    · have h := sine_step (((j : ℝ) + 1) * θ) θ
      rw [hr, show ((j : ℝ) + 1) * θ - θ = j * θ by ring,
        show ((j : ℝ) + 1) * θ + θ = (↑j + 2) * θ by ring, he] at h
      push_cast at he' ⊢
      rw [he'] at h
      linear_combination -h

/-- Rationality from the recurrence. The sine solution certifies a nonzero pivot. -/
theorem rational_profile (hp : Path n u) (hs : Stationary n r u)
    (hr : rate θ = r) (ht : 0 < θ) (hu : θ < angle n) :
    ∃ v : ℕ → ℚ, ∀ j ≤ n, (v j : ℝ) = u j := by
  obtain ⟨a, b, he, hsin⟩ := coefficients hp hs hr n le_rfl
  have hn := hp.pos
  have hpos : 0 < sin (n * θ) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← angle_mul hn]
    exact mul_lt_mul_of_pos_left hu (by positivity)
  have ha : (a : ℝ) ≠ 0 := by
    intro ha
    rw [hsin, ha, zero_mul] at hpos
    exact hpos.false
  have h₁ : (((1 - b) / a : ℚ) : ℝ) = u 1 := by
    push_cast
    rw [div_eq_iff ha]
    linarith [hp.finish]
  have ex (j : ℕ) : ∃ v : ℚ, j ≤ n → (v : ℝ) = u j := by
    by_cases hj : j ≤ n
    · obtain ⟨x, y, h, -⟩ := coefficients hp hs hr j hj
      refine ⟨x * ((1 - b) / a) + y, fun _ => ?_⟩
      rw [Rat.cast_add, Rat.cast_mul, h₁, h]
    · exact ⟨0, fun h => (hj h).elim⟩
  exact Classical.axiomOfChoice ex

theorem rational_data (h : ∃ v : ℕ → ℚ, ∀ j ≤ n, (v j : ℝ) = u j) :
    ∃ a e : ℚ, (a : ℝ) = massArea n u ∧ (e : ℝ) = kinetic n u / 2 := by
  obtain ⟨v, hv⟩ := h
  refine ⟨∑ j ∈ range n, v j * (1 - v j), (∑ j ∈ range n, (v (j + 1) - v j) ^ 2) / 2, ?_, ?_⟩
  · rw [Rat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    push_cast
    rw [hv j (mem_range.mp hj).le]
  · push_cast
    unfold kinetic
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [hv (j + 1) (mem_range.mp hj), hv j (mem_range.mp hj).le, step]

private theorem mixed_identity (hp : Path n u) :
    massArea n u + kinetic n u / 2 =
      1 / 2 + ∑ j ∈ range n, u j * (1 - u (j + 1)) := by
  have h := sum_range_sub (fun j => (u j)^2 / 2) n
  rw [hp.finish, hp.start] at h
  norm_num only [one_pow, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_div, sub_zero] at h
  unfold massArea kinetic
  rw [sum_div, ← h, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold step
  ring

/-- The extra interior term at j = 1 gives the strict inequality in the shear test. -/
theorem strict_data (hn : 3 ≤ n) (hp : Path n u) (hs : ∀ j < n, 0 < step u j) :
    0 < massArea n u ∧ 1 / 2 < massArea n u + kinetic n u / 2 := by
  have h₁ : 0 < u 1 := by simpa [step, hp.start] using hs 0 (by omega)
  have h₂ : u 2 < 1 := by
    have h := hs 2 (by omega)
    rw [step, sub_pos] at h
    exact h.trans_le (hp.bounds hn).2
  have h₃ : u 1 < 1 := (hp.monotone (by decide : 1 ≤ 2) (by omega)).trans_lt h₂
  constructor
  · exact sum_pos' (fun j hj => mul_nonneg (hp.bounds (mem_range.mp hj).le).1
      (sub_nonneg.mpr (hp.bounds (mem_range.mp hj).le).2))
      ⟨1, mem_range.mpr (by omega), mul_pos h₁ (sub_pos.mpr h₃)⟩
  · rw [mixed_identity hp, lt_add_iff_pos_right]
    exact sum_pos' (fun j hj => mul_nonneg (hp.bounds (mem_range.mp hj).le).1
      (sub_nonneg.mpr (hp.bounds (mem_range.mp hj)).2))
      ⟨1, mem_range.mpr (by omega), mul_pos h₁ (sub_pos.mpr h₂)⟩

end Papers.HeineShephard.Arithmetic.Forcing
