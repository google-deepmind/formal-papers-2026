/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Uniform positivity of the weighted Schur fraction inside the bulk -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- At a positive real energy with positive limiting imaginary part, one
neighborhood in both complex arguments works for every inverse weight in [0,1].
The same lower bound therefore works for all population coordinates. -/
theorem companionSchur_interior_lower {E : ℝ} (hE : 0 < E) {m : ℂ} (hm : 0 < m.im) :
    ∃ a > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (z q : ℂ) (τ : ℝ),
      ‖z - (E : ℂ)‖ < δ → ‖q - m‖ < δ → τ ∈ Set.Icc 0 1 →
        a ≤ (-1 / (z*(q+(τ:ℂ)))).im := by
  let b := E*m.im
  let L := ‖m‖ + 2 + E
  let M := (E+1)*(‖m‖+2)
  let δ := min 1 (b/(2*L))
  have hb : 0 < b := mul_pos hE hm
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨(b/2)/M^2, by positivity, δ, hδ, ?_⟩
  intro z q τ hz hq hτ
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδL : δ*L ≤ b/2 := by
    apply (le_div_iff₀ hL).1
    rw [div_div]
    exact min_le_right ..
  have hτ' : ‖(τ : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1] using hτ.2
  have hE' : ‖(E : ℂ)‖ = E := by simp [Complex.norm_real, Real.norm_eq_abs, hE.le]
  have hz' : ‖z‖ ≤ E+1 := by
    calc ‖z‖ ≤ ‖z-(E:ℂ)‖+‖(E:ℂ)‖ := by simpa using norm_add_le (z-(E:ℂ)) (E:ℂ)
         _ ≤ E+1 := by rw [hE']; linarith
  have hq' : ‖q+(τ:ℂ)‖ ≤ ‖m‖+2 := by
    have := norm_add_le (q-m) m
    simp only [sub_add_cancel] at this
    linarith only [this, hq, hδ₁, hτ', norm_add_le q (τ : ℂ)]
  let D := z*(q+(τ:ℂ))
  let D₀ := (E : ℂ)*(m+(τ:ℂ))
  have hclose : ‖D-D₀‖ ≤ b/2 := by
    have he : D-D₀ = (z-(E:ℂ))*(q+(τ:ℂ)) + (E:ℂ)*(q-m) := by dsimp [D,D₀]; ring
    rw [he]
    calc
      _ ≤ ‖(z-(E:ℂ))*(q+(τ:ℂ))‖ + ‖(E:ℂ)*(q-m)‖ := norm_add_le _ _
      _ ≤ δ*(‖m‖+2)+E*δ := by
        rw [norm_mul, norm_mul, hE']
        exact add_le_add (mul_le_mul hz.le hq' (norm_nonneg _) hδ.le)
          (mul_le_mul_of_nonneg_left hq.le hE.le)
      _ = δ*L := by dsimp [L]; ring
      _ ≤ _ := hδL
  have hIm₀ : D₀.im = b := by simp [D₀, b, Complex.mul_im]
  have hIm : b/2 ≤ D.im := by
    have hv := (neg_le_abs (D-D₀).im).trans ((Complex.abs_im_le_norm _).trans hclose)
    simp only [Complex.sub_im, hIm₀] at hv
    linarith
  have hD : D ≠ 0 := by intro h; rw [h] at hIm; simp at hIm; linarith
  have hsize : ‖D‖ ≤ M := by
    dsimp [M,D]
    rw [norm_mul]
    exact mul_le_mul hz' hq' (norm_nonneg _) (by positivity)
  have hfrac : (-1/D).im = D.im/‖D‖^2 := by
    simp [Complex.normSq_eq_norm_sq, neg_div]
  change _ ≤ (-1/D).im
  rw [hfrac]
  calc
    _ ≤ (b/2)/‖D‖^2 := div_le_div_of_nonneg_left
      (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hD))
      (pow_le_pow_left₀ (norm_nonneg _) hsize 2)
    _ ≤ _ := div_le_div_of_nonneg_right hIm (sq_nonneg _)

end Papers.arxiv_2612_42617
