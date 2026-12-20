module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.ExcessMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing the two weights for logarithmic-size witnesses
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

open Filter LocalRepair
open scoped Topology

variable {n k j m : ℕ}

/-- The maximum size tested in the proof of looseness. -/
@[expose] def sizeLimit (n k : ℕ) := 32 * log k ^ 5 * log n

/-- Minimum integer excess excluded from the exploration. -/
@[expose] def threshold (k : ℕ) := ⌈256 * log k ^ 6⌉₊

/-- Weight for each unit of the forcing incidence count. -/
@[expose] def boost (n k j : ℕ) : ℝ := (n : ℝ) / ((k : ℝ) ^ 3 * j)

/-- A uniform margin in the formula size, for all sets up to the required limit. -/
structure Range (n k : ℕ) : Prop where
  pos : 0 < n
  room : 2 * 2 ^ k * (k : ℝ) ^ 3 * sizeLimit n k ≤ sqrt n

theorem eventual_range (k : ℕ) : ∀ᶠ n : ℕ in atTop, Range n k := by
  let C := 2 * 2 ^ k * (k : ℝ) ^ 3 * (32 * log k ^ 5)
  have hs : Tendsto (fun n : ℕ ↦ C * log n / sqrt n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← sqrt_eq_rpow, ← mul_div_assoc, mul_zero] using
      (((isLittleO_log_rpow_atTop one_half_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
  filter_upwards [eventually_gt_atTop 0, hs.eventually_le_const zero_lt_one] with n hn he
  refine ⟨hn, ?_⟩
  rw [sizeLimit, ← mul_assoc]
  exact (div_le_one (sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mp he

theorem Range.weights (h : Range n k) (hk : Scale k) (hj : 0 < j)
    (hl : (j : ℝ) ≤ sizeLimit n k) :
    1 ≤ sqrt n ∧ sqrt n ≤ boost n k j ∧
      boost n k j * ((k : ℝ) * j / n) ≤ 1 / 2 := by
  have hp := hk.kpos
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.pos
  have he : (2 : ℝ) ≤ k := by exact_mod_cast hk.hk
  refine ⟨one_le_sqrt.mpr (by exact_mod_cast h.pos), ?_, ?_⟩
  · have hs : (k : ℝ) ^ 3 * j ≤ sqrt n := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h.room)
      rw [mul_assoc (2 * 2 ^ k)]
      exact le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
    rw [boost, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (sqrt_nonneg n)).trans_eq (mul_self_sqrt hn.le)
  · rw [boost]
    field_simp
    nlinarith only [he]

theorem Range.plain_cost (h : Range n k) (hk : Scale k) (hm : m ≤ 2 ^ k * n)
    (hl : (j : ℝ) ≤ sizeLimit n k) :
    m * (2 * sqrt n * ((k : ℝ) * j / n) ^ 2) ≤ j := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.pos
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega)
  have hs : 2 * 2 ^ k * (k : ℝ) ^ 2 * j ≤ sqrt n := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h.room)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide : 2 ≤ 3)) (by positivity))
      (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (m : ℝ) ≤ 2 ^ k * n by exact_mod_cast hm) (by positivity)) ?_
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sqrt_nonneg n))
    (Nat.cast_nonneg (α := ℝ) j)
  rw [mul_self_sqrt hn.le] at he
  field_simp
  linarith only [he]

theorem boost_cost (hk : Scale k) (hn : 0 < n) (hj : 0 < j)
    (hd : (m : ℝ) / n ≤ repairDensity k) :
    m * ((k : ℝ) / 2 ^ k * (2 * boost n k j * ((k : ℝ) * j / n) ^ 2)) ≤ j := by
  have hp := hk.kpos
  have he : 2 * forcingMean n k m ≤ k := by
    nlinarith only [(forcingMean_mem hk.toLarge hd).2, hk.mean_le, hk.hlk, hk.hl]
  calc
    _ = (2 * forcingMean n k m) / k * j := by unfold forcingMean boost; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr he)

end

end

end Papers.arxiv_2611_05981.Excess
