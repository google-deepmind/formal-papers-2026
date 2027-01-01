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

public import Papers.arxiv_2612_42617.GaussianDecayCount
import Mathlib.Tactic

/-! # The fixed-instance noise profile for Gaussian-decay spectra -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- The Gaussian-decay instance measurement rate. The logarithms use the real convention at zero. -/
noncomputable def gaussianDecayInstanceNoiseProfile (ν c : ℝ) : ℝ :=
  if ν < 2 then c^ν/Real.sqrt (1+Real.log (1/c))
  else if ν = 2 then c^2*Real.log (Real.exp 1+Real.log (1/c))
  else c^2

theorem gaussianDecayInstanceNoiseProfile_bounds {ν c : ℝ} (hν : 1 < ν)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    0 ≤ gaussianDecayInstanceNoiseProfile ν c ∧
    gaussianDecayInstanceNoiseProfile ν c ≤ (Real.exp 1+2)*c := by
  obtain rfl | hc := hc.eq_or_lt
  · simp [gaussianDecayInstanceNoiseProfile, Real.zero_rpow (by linarith : ν ≠ 0)]
  have hl : 0 ≤ Real.log (1/c) := Real.log_nonneg ((le_div_iff₀ hc).2 (by linarith))
  have hroot : 1 ≤ Real.sqrt (1+Real.log (1/c)) := Real.one_le_sqrt.mpr (by linarith)
  have he := Real.exp_pos 1
  have hsq : c^2 ≤ c := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc₁)]
  unfold gaussianDecayInstanceNoiseProfile
  split_ifs with h h
  · constructor
    · exact div_nonneg (Real.rpow_nonneg hc.le _) (by linarith)
    · have hp : c^ν ≤ c := by simpa using Real.rpow_le_rpow_of_exponent_ge hc hc₁ hν.le
      have hd : c^ν/Real.sqrt (1+Real.log (1/c)) ≤ c^ν := by
        exact (div_le_self (Real.rpow_nonneg hc.le _) (by linarith))
      nlinarith [mul_nonneg he.le hc.le]
  · let z := Real.exp 1+Real.log (1/c)
    have hz : 1 ≤ z := by dsimp [z]; linarith [Real.add_one_le_exp 1]
    have hu := Real.log_le_sub_one_of_pos (show 0 < z by linarith)
    have hl' := Real.log_le_sub_one_of_pos (show 0 < 1/c by positivity)
    have hu' : Real.log z ≤ Real.exp 1+1/c := by dsimp [z] at hu; linarith
    refine ⟨mul_nonneg (sq_nonneg _) (Real.log_nonneg hz),?_⟩
    calc
      c^2 * Real.log z ≤ c^2 * (Real.exp 1+1/c) := by gcongr
      _ = c^2 * Real.exp 1+c := by field_simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsq he.le]
  · exact ⟨sq_nonneg _,by nlinarith [mul_nonneg he.le hc.le]⟩

end Papers.arxiv_2612_42617
