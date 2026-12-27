/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
import Papers.arxiv_2609_07802.Recurrence
import Papers.arxiv_2609_07802.Common

/-!
# `α_ℂ(1) = √π/2` and Lemma 5
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory Real Finset

/-- `α_ℂ(1) = √π/2` (Introduction). -/
theorem alphaC_one : alphaC 1 = Real.sqrt π / 2 := by
  have h := Y_one
  rwa [Y_def, Nat.cast_one, Real.one_rpow, one_mul] at h

/-- Closed form of `B_{n+1}` in terms of `h_n`, writing `s = n + 1`. -/
private lemma Bd_succ_eq (n : ℕ) :
    Bd (n + 1) = 8 / (3 * π) * (((n : ℝ) + 1 + 1 / 2) * (Real.sqrt π / 2 * hCoeff n)) /
      (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
  set s : ℝ := (n : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = s := by push_cast; rfl
  have hG : Real.Gamma (s + 1 / 2) = Real.sqrt π / 2 * hCoeff n * (n.factorial : ℝ) := by
    rw [hs_def, show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring, Gamma_add_three_halves,
      hCoeff_def]
    field_simp
  have hG1 : Real.Gamma s = (n.factorial : ℝ) := by
    rw [hs_def, Real.Gamma_nat_eq_factorial]
  rw [Bd_def, hcast, rpow_three_halves hs.le, hG, hG1]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- First inequality of Lemma 5: `α_ℂ(n + 1) < B_{n+1}`. -/
private lemma alphaC_lt_Bd_succ (n : ℕ) : alphaC (n + 1) < Bd (n + 1) := by
  set s : ℝ := (n : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = s := by push_cast; rfl
  have hD : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := rpow_three_halves hs.le
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hspi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hα : alphaC (n + 1) = Y (n + 1) / (s * Real.sqrt s) := by
    rw [Y_def, hcast, hD]; field_simp
  have hh := hCoeff_pos n
  rw [hα, Bd_succ_eq, Y_succ_eq]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hS := convS_lt n
  have he := eCoeff_eq_hCoeff n
  have hpi := Real.pi_pos
  have hsqπ : Real.sqrt π ^ 2 = π := Real.sq_sqrt hpi.le
  calc Real.sqrt π / 2 * convS n < Real.sqrt π / 2 * (4 / π * eCoeff n) :=
        mul_lt_mul_of_pos_left hS (by positivity)
    _ = 8 / (3 * π) * ((s + 1 / 2) * (Real.sqrt π / 2 * hCoeff n)) := by
        rw [he, hs_def]; field_simp; ring

/-- The key estimate behind the second inequality of Lemma 5: `(√π/2) h_n < √(n + 1)`. -/
private lemma sqrt_pi_half_mul_hCoeff_lt (n : ℕ) :
    Real.sqrt π / 2 * hCoeff n < Real.sqrt ((n : ℝ) + 1) := by
  set s : ℝ := (n : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = s := by push_cast; rfl
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hc := pi_mul_halfCoeff_sq_lt (n + 1) (by omega)
  rw [hcast] at hc
  have hhc := hCoeff_eq_halfCoeff n
  rw [← hs_def] at hhc
  have hc0 := halfCoeff_pos (n + 1)
  rw [hhc]
  have h1 : (Real.sqrt π * s * halfCoeff (n + 1)) ^ 2 < Real.sqrt s ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hs.le]
    nlinarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 hsq.le h1
  calc Real.sqrt π / 2 * (2 * s * halfCoeff (n + 1)) =
      Real.sqrt π * s * halfCoeff (n + 1) := by ring
    _ < Real.sqrt s := h2

/-- Second inequality of Lemma 5: `B_{n+1} < (8/(3π))(n + 1 + 1/2)/(n + 1)`. -/
private lemma Bd_succ_lt (n : ℕ) :
    Bd (n + 1) < 8 / (3 * π) * ((((n + 1 : ℕ) : ℝ) + 1 / 2) / ((n + 1 : ℕ) : ℝ)) := by
  set s : ℝ := (n : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = s := by push_cast; rfl
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hspi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hh := hCoeff_pos n
  have key := sqrt_pi_half_mul_hCoeff_lt n
  have hpi := Real.pi_pos
  rw [Bd_succ_eq]
  rw [show 8 / (3 * π) * ((s + 1 / 2) * (Real.sqrt π / 2 * hCoeff n)) / (s * Real.sqrt s) =
      8 / (3 * π) * (s + 1 / 2) / s * ((Real.sqrt π / 2 * hCoeff n) / Real.sqrt s) by
    field_simp, hcast]
  rw [show 8 / (3 * π) * ((s + 1 / 2) / s) = 8 / (3 * π) * (s + 1 / 2) / s * 1 by ring]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rwa [div_lt_one hsq]

/-- **Lemma 5**: `α_ℂ(d) < B_d < (8/(3π))(d + 1/2)/d` for `d ≥ 1`. -/
theorem lemma5 (d : ℕ) (hd : 1 ≤ d) :
    alphaC d < Bd d ∧ Bd d < 8 / (3 * π) * (((d : ℝ) + 1 / 2) / d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact ⟨alphaC_lt_Bd_succ n, Bd_succ_lt n⟩

end Papers.arxiv_2609_07802
