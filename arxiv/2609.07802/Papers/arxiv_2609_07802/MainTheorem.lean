/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
import Papers.arxiv_2609_07802.Corollary2
import Papers.arxiv_2609_07802.QBounds
import Papers.arxiv_2609_07802.Identify
import Papers.arxiv_2609_07802.Lemma5

/-!
# Lemma 6, Theorem 1, Corollary 2, and the Introduction's consequences
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory Real Finset

/-- (4.6), the stronger form proved in Lemma 6, valid for all `0 < t < 1`. -/
theorem curvature_series_comparison {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    64 / (3 * t ^ 4) * ((1 + t) ^ ((3 : ℝ) / 2) + (1 - t) ^ ((3 : ℝ) / 2) - 2 - 3 / 4 * t ^ 2) <
      -Real.log (1 - t) / (t * (1 + t / 2)) := by
  simpa [phi_def] using curvature_lt ht0 ht1

/-- **Lemma 6**: `q_d < 3 log((d+1)/d) / (64 √(d+1) (d + 3/2))` for `d ≥ 2`. -/
theorem lemma6 (d : ℕ) (hd : 2 ≤ d) :
    qd d < 3 / (64 * Real.sqrt ((d : ℝ) + 1) * ((d : ℝ) + 3 / 2)) *
      Real.log (((d : ℝ) + 1) / d) :=
  qd_lt_of_one_le d (by omega)

/-- **Theorem 1** (1.7): for every `d ≥ 1`,
`0 < (ℓ_d − 10/3)/(8π d^{3/2}(d+1)^{3/2}) < Δ_d`
and `Δ_d < (H_d + 6 log 2 − 10/3)/(8π d^{3/2}(d+1)^{3/2})`. -/
theorem theorem1 (d : ℕ) (hd : 1 ≤ d) :
    0 < (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) ∧
      (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) <
        Delta d ∧
      Delta d < ((harmonic d : ℝ) + 6 * Real.log 2 - 10 / 3) /
        (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
  theorem1_proof d hd

/-- Equation (1.8): the enclosure width in Theorem 1. -/
theorem enclosure_width (d : ℕ) (hd : 1 ≤ d) :
    let w := ((harmonic d : ℝ) - Real.log d - Real.eulerMascheroniConstant) /
      (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2))
    0 < w ∧ w < 1 / (16 * π * (d : ℝ) ^ ((5 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) ∧
      1 / (16 * π * (d : ℝ) ^ ((5 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) <
        1 / (16 * π * (d : ℝ) ^ 4) := by
  intro w
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpos := harmonic_sub_log_sub_gamma_pos d hd
  have hlt := harmonic_sub_log_sub_gamma_lt d hd
  have hA : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hB : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  have h52 : (d : ℝ) ^ ((5 : ℝ) / 2) = (d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hd0, Real.rpow_one]
  have h4 : (d : ℝ) ^ 4 = (d : ℝ) ^ ((5 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hd0]; norm_num
  have hmono : (d : ℝ) ^ ((3 : ℝ) / 2) < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow hd0.le (by linarith) (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · calc w < (1 / (2 * d)) /
          (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
          div_lt_div_of_pos_right hlt (by positivity)
      _ = 1 / (16 * π * (d : ℝ) ^ ((5 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
          rw [h52]; field_simp; ring
  · rw [h4]
    apply one_div_lt_one_div_of_lt (by positivity)
    have : 0 < 16 * π * (d : ℝ) ^ ((5 : ℝ) / 2) := by positivity
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_left hmono this

/-- `Λ_d > 0` (1.10). -/
theorem Lambda_pos (d : ℕ) (hd : 1 ≤ d) : 0 < Lambda d := Lambda_pos' d hd

/-- `Ω_d > 0` (text after (1.11)). -/
theorem Omega_pos (d : ℕ) (hd : 1 ≤ d) : 0 < Omega d := Omega_pos' d hd

/-- **Corollary 2** (1.12): `8/(3π) + Λ_d < α_ℂ(d) < 8/(3π) + Ω_d` for every `d ≥ 1`. -/
theorem corollary2 (d : ℕ) (hd : 1 ≤ d) :
    8 / (3 * π) + Lambda d < alphaC d ∧ alphaC d < 8 / (3 * π) + Omega d :=
  ⟨corollary2_lower d hd, corollary2_upper d hd⟩

/-- `Δ_d > 0` for `d ≥ 1`. -/
theorem Delta_pos (d : ℕ) (hd : 1 ≤ d) : 0 < Delta d :=
  (theorem1_lower_pos d hd).trans (theorem1_lower d hd)

/-- Consequence of Theorem 1: `α_ℂ` is strictly decreasing on `d ≥ 1`. -/
theorem strictAntiOn_alphaC : StrictAntiOn alphaC (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  induction b, hab using Nat.le_induction with
  | base => have := Delta_pos a ha; rw [Delta_def] at this; linarith
  | succ b hab ih =>
    have h1 := ih (by omega)
    have := Delta_pos b (by omega)
    rw [Delta_def] at this
    linarith

/-- Equation (1.9): `8/(3π) < α_ℂ(d) ≤ √(π/4)` for every `d ≥ 1`. -/
theorem alphaC_bounds (d : ℕ) (hd : 1 ≤ d) :
    8 / (3 * π) < alphaC d ∧ alphaC d ≤ Real.sqrt (π / 4) := by
  refine ⟨by linarith [corollary2_lower d hd, Lambda_pos d hd], ?_⟩
  have h1 : Real.sqrt (π / 4) = Real.sqrt π / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, ← alphaC_one]
  exact strictAntiOn_alphaC.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd) hd

/-- Equation (1.20): the decrement of the squared approximation ratio. -/
theorem sq_decrement_bound (d : ℕ) (hd : 1 ≤ d) :
    (16 / (3 * π) + Lambda d + Lambda (d + 1)) * ((ell d - 10 / 3) /
        (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2))) <
      alphaC d ^ 2 - alphaC (d + 1) ^ 2 ∧
    0 < (16 / (3 * π) + Lambda d + Lambda (d + 1)) * ((ell d - 10 / 3) /
        (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
  obtain ⟨hL0, hL, -⟩ := theorem1 d hd
  have hc1 := corollary2_lower d hd
  have hc2 := corollary2_lower (d + 1) (by omega)
  have hΛ1 := Lambda_pos d hd
  have hΛ2 := Lambda_pos (d + 1) (by omega)
  have hS : 0 < 16 / (3 * π) + Lambda d + Lambda (d + 1) := by positivity
  set L := (ell d - 10 / 3) /
    (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2))
  have hsum : 16 / (3 * π) + Lambda d + Lambda (d + 1) < alphaC d + alphaC (d + 1) := by
    have : 16 / (3 * π) = 8 / (3 * π) + 8 / (3 * π) := by ring
    linarith
  have hfac : alphaC d ^ 2 - alphaC (d + 1) ^ 2 = (alphaC d + alphaC (d + 1)) * Delta d := by
    rw [Delta_def]; ring
  refine ⟨?_, mul_pos hS hL0⟩
  rw [hfac]
  calc (16 / (3 * π) + Lambda d + Lambda (d + 1)) * L
      < (alphaC d + alphaC (d + 1)) * L := mul_lt_mul_of_pos_right hsum hL0
    _ < (alphaC d + alphaC (d + 1)) * Delta d :=
        mul_lt_mul_of_pos_left hL (hS.trans hsum)

/-- Equation (1.21): bounds on the approximation ratio `α_ℂ(d)²`. -/
theorem sq_bounds (d : ℕ) (hd : 1 ≤ d) :
    (8 / (3 * π) + Lambda d) ^ 2 < alphaC d ^ 2 ∧ alphaC d ^ 2 < (8 / (3 * π) + Omega d) ^ 2 := by
  obtain ⟨h1, h2⟩ := corollary2 d hd
  have h0 : 0 < 8 / (3 * π) + Lambda d := by have := Lambda_pos d hd; positivity
  exact ⟨pow_lt_pow_left₀ h1 h0.le two_ne_zero,
    pow_lt_pow_left₀ h2 (h0.trans h1).le two_ne_zero⟩

end Papers.arxiv_2609_07802
