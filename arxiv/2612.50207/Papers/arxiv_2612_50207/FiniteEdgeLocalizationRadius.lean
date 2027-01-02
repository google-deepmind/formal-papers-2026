/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # A uniform radius for the upper half-plane root near a regular edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- A cubic localization inequality puts the inverse in any prescribed disk for
a sufficiently small spectral displacement, uniformly in the dimension and weights. -/
theorem finiteEdge_localization_radius {g U K b : ℝ} (hg : 0 < g) (hU : 0 < U)
    (hK : 0 ≤ K) (hb : 0 < b) :
    ∃ η > (0:ℝ), ∀ {γ u W : ℝ} {z : ℂ}, g ≤ γ → 0 ≤ u → u ≤ U → 0 ≤ W → W ≤ η →
      γ * ‖z-(u:ℂ)‖^3 ≤ 2 * W * u^3 * ‖z‖ * (1+K*‖z‖)^2 → ‖z-(u:ℂ)‖ < b := by
  let D := 1+U/b
  let F := 1/b+K*D
  let T := 2*U^3*D*F^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨g/(2*T), by positivity, ?_⟩
  intro γ u W z hγ hu huU hW hWη hc
  by_contra! hfar
  let d := ‖z-(u:ℂ)‖
  have hbd : b ≤ d := hfar
  have hd : 0 < d := hb.trans_le hbd
  have hUd : U ≤ U/b*d := by
    calc U = U/b*b := (div_mul_cancel₀ U hb.ne').symm
         _ ≤ U/b*d := mul_le_mul_of_nonneg_left hbd (by positivity)
  have hone : 1 ≤ 1/b*d := by
    calc (1:ℝ) = 1/b*b := (div_mul_cancel₀ 1 hb.ne').symm
         _ ≤ 1/b*d := mul_le_mul_of_nonneg_left hbd (by positivity)
  have hz : ‖z‖ ≤ D*d := by
    have htriangle := norm_add_le (z-(u:ℂ)) (u:ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at htriangle
    change d + u ≥ ‖z‖ at htriangle
    dsimp only [D]
    nlinarith only [htriangle,huU,hUd]
  have hden : 1+K*‖z‖ ≤ F*d := by
    dsimp only [F]
    nlinarith only [hone,mul_le_mul_of_nonneg_left hz hK]
  have hbound : γ * d^3 ≤ W*T*d^3 := by
    calc
      γ * d^3 ≤ 2*W*u^3*‖z‖*(1+K*‖z‖)^2 := hc
      _ ≤ 2*W*U^3*(D*d)*(F*d)^2 := by gcongr
      _ = W*T*d^3 := by dsimp [T]; ring
  have hγ' := le_of_mul_le_mul_right hbound (pow_pos hd 3)
  have hhalf : W*T ≤ g/2 := by
    calc W*T ≤ (g/(2*T))*T := mul_le_mul_of_nonneg_right hWη hT.le
         _ = g/2 := by field_simp
  linarith

end Papers.arxiv_2612_50207
