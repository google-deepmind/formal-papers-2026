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

public import Papers.fourier_ten_percent.FourierFreeModelStageTests
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A single coefficient bound for the observation tests on the entire
exterior shift interval. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open FourierScalarRevealPencil FourierBinaryBranch

theorem testMass_bound {ρ x hi : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hx : 1 + edge ρ < x) (hhi : x ≤ hi) :
    0 ≤ testMass ρ x ∧ testMass ρ x ≤ (3 * |hi| + 2) * 2 := by
  obtain ⟨hp,hz⟩ := parameter_correct hρ half hx
  have hp' := (Real.sqrt_nonneg _).trans_lt hp
  have v : 0 ≤ variance ρ := mul_nonneg hρ.le (by linarith)
  have epos : 0 ≤ upperEffective ρ x := add_nonneg hρ.le (div_nonneg v hp'.le)
  have ex : upperEffective ρ x ≤ x := by
    unfold upperEffective effective
    unfold z at hz
    linarith
  have xx := (epos.trans ex)
  unfold testMass
  rw [abs_of_nonneg epos,abs_of_nonneg xx,abs_of_nonneg (xx.trans hhi)]
  constructor <;> linarith

/-- The constants depend on the target interval and approximation scale.
Both costs grow at most exponentially in the test order. -/
theorem uniform_test_costs (ρ lo hi K a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ x ∈ Set.Icc lo hi, ∀ m : ℕ,
      cutoffCost K a (testMass ρ x) m ≤ B * C ^ m ∧ inverseCost K (testMass ρ x) m ≤ B * C ^ m := by
  let T := (3*|hi|+2)*2
  let β := |(K^2)⁻¹|
  let b := |K^2/(K^2-a^2)| + |(K^2-a^2)⁻¹| * T^2
  let c := 2*(1+β*T^2)
  let B := max 1 (β*T)
  let C := max 1 (max b c)
  have hb : 1≤B := le_max_left _ _
  have hc : 1≤C := le_max_left _ _
  refine ⟨B,C,hb,hc,?_⟩
  intro x hx m
  obtain ⟨h0,hT⟩ := testMass_bound hρ half (hlo.trans_le hx.1) hx.2
  have hβ : 0≤β := abs_nonneg _
  have hsq : (testMass ρ x)^2≤T^2 := pow_le_pow_left₀ h0 hT 2
  have Hc : b ≤ C := (le_max_left b c).trans (le_max_right _ _)
  have Hd : c ≤ C := (le_max_right b c).trans (le_max_right _ _)
  constructor
  · unfold cutoffCost
    apply le_trans _ (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hc) m) hb)
    apply pow_le_pow_left₀ (by positivity)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))).trans Hc
  · apply mul_le_mul ((mul_le_mul_of_nonneg_left hT hβ).trans (le_max_right _ _))
        _ _ (zero_le_one.trans hb)
    · apply (inverse_test_geometric_cost K _ m).trans
      apply pow_le_pow_left₀ (by positivity)
      have step := add_le_add (le_rfl (a := 1)) (mul_le_mul_of_nonneg_left hsq hβ)
      exact (mul_le_mul_of_nonneg_left step (by norm_num : (0:ℝ)≤2)).trans Hd
    · exact Finset.sum_nonneg fun k _ => pow_nonneg (by positivity) _

end FourierFreeModel

end

end Papers.fourier_ten_percent
