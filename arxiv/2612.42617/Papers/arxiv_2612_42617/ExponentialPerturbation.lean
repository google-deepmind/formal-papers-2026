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

public import Papers.arxiv_2612_42617.ExponentialCount
public import Papers.arxiv_2612_42617.CrossoverMeasurementBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-! # A resolved measurement direction for exponential spectra -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ} {η L U R ν : ℝ}

/-- Rounding the logarithmic rank down puts an eigenvalue between c and Kc.
The rank cap is explicit and the envelope may contain ties. -/
theorem exponential_measurement_pivot (c : ℝ≥0) (hs : HasExponentialSpectrum d η L U)
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hc : 0 < c)
    (hfirst : (c : ℝ) ≤ L * Real.exp (-η)) (hcap : Real.log (L / (c : ℝ)) / η ≤ (p : ℝ)) :
    ∃ i, (c:ℝ) ≤ d i ∧ d i ≤ (U*Real.exp η/L)*(c:ℝ) := by
  have hc' : 0 < (c:ℝ) := hc
  let y := Real.log (L/(c:ℝ))/η
  have hy : 1 ≤ y := (exponential_index_iff hη hL hc').mp (by simpa using hfirst)
  let k := ⌊y⌋₊
  have hk : 1 ≤ k := (Nat.one_le_floor_iff y).mpr hy
  have hky : (k:ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hkp : k ≤ p := by exact_mod_cast hky.trans hcap
  let i : Fin p := ⟨k-1, by omega⟩
  have hj : i.val+1 = k := by dsimp [i]; omega
  have hd := hs i
  rw [hj] at hd
  refine ⟨i, ((exponential_index_iff hη hL hc').mpr hky).trans hd.1, hd.2.trans ?_⟩
  have hnext : y ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one y).le
  have hlog : -η*y = -Real.log (L/(c:ℝ)) := by dsimp [y]; field_simp
  have hshift : -η*(k:ℝ) ≤ -η*y+η := by nlinarith [mul_le_mul_of_nonneg_left hnext hη.le]
  calc U*Real.exp (-η*(k:ℝ)) ≤ U*Real.exp (-η*y+η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hshift) hU.le
       _ = _ := by rw [Real.exp_add,hlog,Real.exp_neg,Real.exp_log (div_pos hL hc')]; field_simp

/-- The clean and measurement functionals on one exponential spectrum.
Only measurement noise above the clean scale needs a logarithmic rank inside
the ambient dimension. There is no lower cutoff on the measurement variance. -/
theorem exponential_instanceMatchingFunctional (σsq : ℝ≥0) {J : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hJ : 0 < J) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (c : ℝ≥0) {x : ℝ},
      HasExponentialSpectrum d η L U → 0 < p → 0 < x →
      x ≤ cleanCrossoverScale n {d} R ν σsq → cleanCrossoverScale n {d} R ν σsq ≤ J*x →
      Real.log (L/x)/η ≤ (p:ℝ) → (c:ℝ) ≤ 1 → (c:ℝ) ≤ L*Real.exp (-η) →
      let V := x^ν + (c:ℝ)^(min ν 2)
      let S := classStructuredRate n {d} c σsq ν R + sourcePerturbationRate d c ν R
      m*V ≤ S ∧ S ≤ M*V := by
  let D := L*Real.exp (-η)
  let K := U*Real.exp η/L
  let H := R^2*D^(ν+1)/(U+1)^3
  let G := R^2/(1+K)^3
  let B := R^2*(max 1 U)^(ν-min ν 2)
  have hD : 0 < D := mul_pos hL (Real.exp_pos _)
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨l,u,hl,hu,h⟩ := crossover_measurement_sum_bounds (B:=B) σsq hR hν hJ hσ hH hG
  refine ⟨l,u,hl,hu,?_⟩
  intro p n d c x hs hp hx hxt htx hcap hc₁ hcD
  have hd (i : Fin p) : 0 ≤ d i ∧ d i ≤ U := by
    refine ⟨(mul_nonneg hL.le (Real.exp_pos _).le).trans (hs i).1,(hs i).2.trans ?_⟩
    apply mul_le_of_le_one_right hU.le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hη.le) (Nat.cast_nonneg _))
  let i : Fin p := ⟨0,hp⟩
  have hi : D ≤ d i := by simpa [D,i] using (hs i).1
  refine h d c hx hxt htx hc₁ (pivot_perturbation_lower_head c i hD hν ⟨hi,(hd i).2⟩ hc₁)
    (fun hxc => ?_) (boundedSpectrum_perturbation_upper c hd hν)
  have hc' := hx.trans hxc
  have hcapc := (div_le_div_of_nonneg_right (Real.log_le_log (div_pos hL hc')
    (div_le_div_of_nonneg_left hL.le hx hxc.le)) hη.le).trans hcap
  obtain ⟨j,hj₁,hj₂⟩ := exponential_measurement_pivot c hs hη hL hU hc' hcD hcapc
  exact pivot_perturbation_lower_crossing c hK hν hc' j hj₁ hj₂

end Papers.arxiv_2612_42617
