/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PhaseOddSharp
public import Papers.quantum_learning_and_measurement.PhaseDiscount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dilution and two quantitative guarantees for a single parity bit

No lower bound on the contrast is assumed. The retained fraction equals
one at zero, and every sufficiently small observed gap forces no dilution.
-/

noncomputable section
namespace Phase

/-- Retain at most 3/2 units of scaled absolute contrast. -/
def retained (b : ℝ) : ℝ := if b ≤ 3/2 then 1 else 3/(2*b)

lemma retained_eq {b : ℝ} (hb : 0 < b) :
    retained b = min 1 (3/(2*b)) := by
  unfold retained
  split
  · exact (min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))).symm
  · exact (min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))).symm

lemma retained_bounds (b : ℝ) : 0 ≤ retained b ∧ retained b ≤ 1 ∧
    retained b * b = min b (3/2) := by
  unfold retained
  split
  · rename_i h
    simp [min_eq_left h]
  · rename_i h
    have hp : 0 < b := by linarith
    rw [min_eq_right (le_of_not_ge h)]
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), by field_simp⟩

lemma cubic_le_exp {y : ℝ} (hy : y ≤ 1 / 2) : (1-y/3)^3 ≤ Real.exp (-y) := by
  have h : -((3:ℕ):ℝ) ≤ -y := by norm_num; linarith
  simpa [sub_eq_add_neg,neg_div] using Real.one_add_div_pow_le_exp h

lemma exp_neg_half_lower {y : ℝ} (hy : y ≤ 1 / 2) : 3/5 ≤ Real.exp (-y) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hy))
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h := Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

/-- The odd estimate with the visibility factor already included. -/
theorem power_lower_visible {c h : ℂ} {n : ℕ} {y u : ℝ} (hn : 1 ≤ n)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hc : (n : ℝ) * (1 - ‖c‖) ≤ y)
    (hu : (n : ℝ) * ‖h‖ ≤ u) (hu' : u ≤ 1) :
    (n:ℝ)*‖h‖*Real.exp (-y)*(1-u^2/(6*(1-u^2/20))) ≤ ‖(c+h)^n-(c-h)^n‖/2 := by
  have h0 : 0 ≤ u := le_trans (by positivity) hu
  have hvis := QuantumLearning.Phase.visibility n hn y ‖c‖ hy hy' (norm_nonneg _) hc
  have hden : 0 < 6*(1-u^2/20) := by nlinarith
  have hfrac : 0 ≤ 1-u^2/(6*(1-u^2/20)) := sub_nonneg.mpr
    ((div_le_one hden).mpr (by nlinarith))
  by_cases hpos : 0 < ‖c‖
  · have hrel : ((n:ℝ)-1)*‖h‖ ≤ u*‖c‖ := by
      calc
        _ ≤ ((n:ℝ)*‖c‖)*‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (n:ℝ)*‖h‖*‖c‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvis (by positivity)) hfrac)
      (power_lower_sharp c h n hn hpos u h0 hu' hrel)
  · have he : ‖c‖ = 0 := le_antisymm (le_of_not_gt hpos) (norm_nonneg _)
    rw [he, sub_zero, mul_one] at hc
    have hn' : n ≤ 1 := by exact_mod_cast (hc.trans hy')
    have heq := le_antisymm hn' hn
    rw [heq, Nat.cast_one, pow_one, pow_one, show c+h-(c-h) = 2*h by ring, norm_mul,
      Complex.norm_ofNat, one_mul]
    have h1 : ‖h‖ * Real.exp (-y) ≤ ‖h‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
    have h2 : 1-u^2/(6*(1-u^2/20)) ≤ 1 := sub_le_self _ (by positivity)
    linarith only [h1, mul_le_of_le_one_right
      (show 0 ≤ ‖h‖ * Real.exp (-y) by positivity) h2]

/-- A single length-n experiment gives a constant fraction for every
contrast and an almost linear gap whenever its own gap is small. -/
theorem parity_estimate {c h : ℂ} {n : ℕ} {y b₀ r : ℝ} (hn : 1 ≤ n)
    (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) (hc : (n : ℝ) * (1 - c.re) ≤ y)
    (hh : (n : ℝ) * ‖h‖ = min b₀ (3 / 2) / 2) (hr : r ≤ (1 - y / 3) ^ 3 * b₀) :
    9/20 * Real.exp (-y) * min b₀ (3/2) ≤ ‖(c+h)^n-(c-h)^n‖/2 ∧
    2/5 * min 1 r ≤ ‖(c+h)^n-(c-h)^n‖/2 ∧
    (‖(c+h)^n-(c-h)^n‖/2 ≤ 1/32 → b₀ < 1/8 ∧ 499/1000 * r ≤ ‖(c+h)^n-(c-h)^n‖/2) := by
  have hb : 0 ≤ min b₀ (3/2) := by
    linarith only [hh, show 0 ≤ (n:ℝ)*‖h‖ by positivity]
  have hb₀ : 0 ≤ b₀ := hb.trans (min_le_left _ _)
  have he := exp_neg_half_lower hy'
  have hvc : (n:ℝ)*(1-‖c‖) ≤ y :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (Complex.re_le_norm c) _)
      (Nat.cast_nonneg _)) hc
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (cubic_le_exp hy') hb₀)
  have hu : (n:ℝ)*‖h‖ ≤ 3/4 := by linarith only [hh, min_le_right b₀ (3/2)]
  have hbase := power_lower_visible hn hy (by linarith) hvc hu (by norm_num)
  rw [hh] at hbase
  have hgap : 9/20 * Real.exp (-y) * min b₀ (3/2) ≤ ‖(c+h)^n-(c-h)^n‖/2 := by
    linarith only [hbase, mul_nonneg (Real.exp_pos (-y)).le hb]
  have hcoarse : 27/100 * min b₀ (3/2) ≤ ‖(c+h)^n-(c-h)^n‖/2 := by
    linarith only [hgap, mul_le_mul_of_nonneg_right he hb]
  refine ⟨hgap,?_,fun hsmall => ?_⟩
  · rcases le_total b₀ (3/2) with hle|hle
    · rw [min_eq_left hle] at hgap
      linarith only [min_le_right 1 r, hr', hgap, mul_nonneg (Real.exp_pos (-y)).le hb₀]
    · rw [min_eq_right hle] at hcoarse
      linarith only [min_le_left 1 r, hcoarse]
  · have hlt : b₀ < 1/8 := by
      by_contra! hge
      linarith only [hsmall, hcoarse, le_min hge (show (1:ℝ)/8 ≤ 3/2 by norm_num)]
    rw [min_eq_left (show b₀ ≤ 3/2 by linarith)] at hh
    have hu' : (n:ℝ)*‖h‖ ≤ 1/16 := by linarith only [hh,hlt]
    have h' := power_lower_visible hn hy (by linarith) hvc hu' (by norm_num)
    rw [hh] at h'
    exact ⟨hlt,by linarith only [h',hr',mul_nonneg (Real.exp_pos (-y)).le hb₀]⟩


end Phase
end

end Papers.quantum_learning_and_measurement
