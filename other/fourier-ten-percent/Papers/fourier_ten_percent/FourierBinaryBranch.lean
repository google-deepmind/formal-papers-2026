/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit regular scalar branch for two free Bernoulli projections.
This verifies the analytic parameters at the positive edge. Identification
with the free resolvent uses the operator construction. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryBranch

/-- Variance of a Bernoulli variable with success probability ρ. -/
@[expose] def variance (ρ : ℝ) : ℝ := ρ*(1-ρ)

/-- Right spectral edge on the centered scale for two Bernoulli projections of density ρ. -/
@[expose] noncomputable def edge (ρ : ℝ) : ℝ := 2*Real.sqrt (variance ρ)

/-- Cauchy transform of the Bernoulli measure on zero and one. -/
@[expose] def cauchy (ρ v : ℝ) : ℝ := (1-ρ)/v + ρ/(v-1)

/-- Bernoulli resolvent argument in the exterior-branch parameter t. -/
@[expose] def V (ρ t : ℝ) : ℝ := 1-ρ+t

/-- Spectral coordinate of the exterior branch as a function of t. -/
@[expose] def z (ρ t : ℝ) : ℝ := 1+t+variance ρ/t

/-- Effective scalar on the branch parametrized by t. -/
@[expose] def effective (ρ t : ℝ) : ℝ := ρ+variance ρ/t

/-- Larger quadratic root giving the exterior-branch parameter at x. -/
@[expose] noncomputable def parameter (ρ x : ℝ) : ℝ :=
  (x-1+Real.sqrt ((x-1)^2-4*variance ρ))/2

private theorem sqrt_gt_ρ {ρ : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) :
    ρ < Real.sqrt (variance ρ) := by
  classical
  have hq : 0 ≤ variance ρ := by unfold variance; exact mul_nonneg hρ.le (by linarith)
  have hs := Real.sq_sqrt hq
  by_contra! h
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hpositive : 0 < ρ*(1-2*ρ) := mul_pos hρ (by linarith)
  rw [hs] at hh
  unfold variance at hh
  nlinarith

/-- The larger quadratic root lies on the stable branch and realizes the
prescribed spectral shift. -/
theorem parameter_correct {ρ x : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (hx : 1 + edge ρ < x) :
    Real.sqrt (variance ρ) < parameter ρ x ∧
    z ρ (parameter ρ x)=x := by
  have hq : 0 ≤ variance ρ := by unfold variance; exact mul_nonneg hρ.le (by linarith)
  have sq := Real.sq_sqrt hq
  have hx' : 2*Real.sqrt (variance ρ) < x-1 := by unfold edge at hx; linarith
  have discr : 0 ≤ (x-1)^2-4*variance ρ := by
    have hx'' := pow_le_pow_left₀ (show 0≤2*Real.sqrt (variance ρ) by positivity) hx'.le 2
    nlinarith
  have hroot := Real.sq_sqrt discr
  have hbig : Real.sqrt (variance ρ) < parameter ρ x := by
    unfold parameter
    linarith [Real.sqrt_nonneg ((x-1)^2-4*variance ρ)]
  refine ⟨hbig,?_⟩
  have hpos : 0 < parameter ρ x := (Real.sqrt_nonneg _).trans_lt hbig
  have hquad :
      (parameter ρ x)^2-(x-1)*parameter ρ x+variance ρ = 0 := by
    unfold parameter
    nlinarith
  unfold z
  field_simp [hpos.ne']
  nlinarith

/-- The scalar equations, strict positivity, and the stability margin at an
exterior parameter. The effective color and both genuine atoms have positive
resolvent denominators. -/
theorem regular_parameters {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (ht : Real.sqrt (variance ρ) < t) :
    1 < V ρ t ∧ 0 < cauchy ρ (V ρ t) ∧
    2*V ρ t=z ρ t+(cauchy ρ (V ρ t))⁻¹ ∧
    V ρ t-(cauchy ρ (V ρ t))⁻¹=effective ρ t ∧
    0 < V ρ t-effective ρ t ∧ variance ρ/t^2 < 1 := by
  have hq : 0 ≤ variance ρ := by unfold variance; exact mul_nonneg hρ.le (by linarith)
  have ht0 : 0<t := (Real.sqrt_nonneg _).trans_lt ht
  have htp : ρ<t := (sqrt_gt_ρ hρ half).trans ht
  have hv : 1 < V ρ t := by unfold V; linarith
  have hv0 : 0 < V ρ t := by linarith
  have hv1 : 0 < V ρ t-1 := by linarith
  have hG : cauchy ρ (V ρ t) = t/(V ρ t*(V ρ t-1)) := by
    unfold cauchy
    field_simp [hv0.ne',hv1.ne']
    unfold V
    ring
  have hgpos : 0 < cauchy ρ (V ρ t) := hG ▸ div_pos ht0 (mul_pos hv0 hv1)
  have hinv : (cauchy ρ (V ρ t))⁻¹=V ρ t*(V ρ t-1)/t := by rw [hG,inv_div]
  have he : V ρ t-(cauchy ρ (V ρ t))⁻¹=effective ρ t := by
    rw [hinv]
    unfold V effective variance
    field_simp
    ring
  have hz : 2*V ρ t-(cauchy ρ (V ρ t))⁻¹=z ρ t := by
    calc
      _ = V ρ t+(V ρ t-(cauchy ρ (V ρ t))⁻¹) := by ring
      _ = _ := by rw [he]; unfold V effective z; ring
  have hs := Real.sq_sqrt hq
  have sqt : variance ρ < t^2 := by
    rw [← hs]
    exact pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) (by decide)
  refine ⟨hv,hgpos,by linarith,he,?_,(div_lt_one (sq_pos_of_pos ht0)).2 sqt⟩
  rw [← he]
  simpa using inv_pos.mpr hgpos

/-- The first endpoint used in the manuscript is exactly 3/5. -/
theorem one_tenth_edge : edge (1/10) = 3/5 := by
  unfold edge variance
  suffices h : Real.sqrt ((1/10)*(1-1/10)) = 3/10 by rw [h]; norm_num
  rw [show (1/10:ℝ)*(1-1/10)=(3/10:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]

end FourierBinaryBranch

end

end Papers.fourier_ten_percent
