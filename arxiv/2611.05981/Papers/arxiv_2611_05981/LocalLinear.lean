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

public import Papers.arxiv_2611_05981.LocalMachine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A linear worst-case time bound at any fixed width
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

open Real Filter
open scoped Topology

variable {n m k : ℕ}

theorem width_pos (n : ℕ) : 0 < width n := Nat.succ_pos _

theorem width_clauses (hm : m ≤ 2 ^ k * n) : width m ≤ k + width n := by
  refine Nat.log_lt_of_lt_pow' (by have := width_pos n; omega) ?_
  rw [pow_add]
  exact lt_of_le_of_lt hm (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by positivity))

theorem rounds_width (hk : 2 ≤ k) (n : ℕ) : rounds n k ≤ width n * 16 := by
  refine (Nat.log_mono (by decide : 1 < 2) hk le_rfl).trans (le_of_lt ?_)
  refine Nat.log_lt_of_lt_pow' (by have := width_pos n; positivity) ?_
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)

theorem span_width (hk : 2 ≤ k) (hm : m ≤ 2 ^ k * n) :
    span n m k (rounds n k) ≤ (20 + 2 * k) * width n := by
  have h := width_pos n
  have hl := Nat.le_mul_of_pos_right k h
  unfold span
  nlinarith only [h, hl, rounds_width hk n, width_clauses hm]

theorem width_log (hn : 0 < n) (hl : 1 ≤ log n) : (width n : ℝ) ≤ 3 * log n := by
  have he : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hs := Real.log_le_log (by positivity) he
  rw [log_pow] at hs
  have ha : 1 / 2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [width, Nat.cast_add, Nat.cast_one]
  linarith only [hs, hl, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (Nat.log 2 n))]

theorem span_eventually (hk : 2 ≤ k) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m, m ≤ 2 ^ k * n → 64 * span n m k (rounds n k) ^ D ≤ n := by
  let C := (20 + 2 * k : ℝ) * 3
  have ht : Tendsto (fun n : ℕ ↦ 64 * C ^ D * log n ^ D / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_one, rpow_natCast, ← mul_div_assoc, mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop (D : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (64 * C ^ D))
  filter_upwards [eventually_gt_atTop 0, ht.eventually_le_const zero_lt_one,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn he hl
  intro m hm
  have hs := Nat.cast_le (α := ℝ) |>.mpr (span_width hk hm)
  push_cast at hs
  have hh : (span n m k (rounds n k) : ℝ) ≤ C * log n := by
    rw [show C * log n = (20 + 2 * k : ℝ) * (3 * log n) by unfold C; ring]
    exact hs.trans (mul_le_mul_of_nonneg_left (width_log hn hl) (by positivity))
  have hu := (div_le_one (Nat.cast_pos (α := ℝ) |>.mpr hn)).mp he
  rw [mul_assoc, ← mul_pow] at hu
  exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh D)
    (by norm_num : (0 : ℝ) ≤ 64)).trans hu

/-- One program works for all sizes and all formulas at fixed k and b,
including calls on inputs outside the high-probability set of solutions. -/
@[expose] def Linear (p : Program) (k b C n : ℕ) : Prop :=
  ∀ m, m ≤ 2 ^ k * n → ∀ F : Formula n m, (∀ c, (F c).vars.card ≤ k) →
    ∀ (x : Assignment n) (v : Fin n),
      (machine p k F x v).value = code (run k b F x v) ∧ (machine p k F x v).ticks ≤ C * n

theorem linear (hk : 2 ≤ k) (b : ℕ) :
    ∃ (p : Program) (C : ℕ), ∀ᶠ n : ℕ in atTop, Linear p k b C n := by
  obtain ⟨p, D, hp⟩ := program b
  refine ⟨p, unitCost k * (2 + 2 ^ k) + 1, ?_⟩
  filter_upwards [span_eventually hk (D + 1), eventually_gt_atTop 0] with n hs hn
  intro m hm F hw x v
  obtain ⟨he, ht⟩ := hp.clock hw x v
  have hl : n + m + 1 ≤ (2 + 2 ^ k) * n := by rw [add_mul]; omega
  exact ⟨he, ht.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hl)
    (hs m hm)).trans_eq (by ring))⟩

end

end

end Papers.arxiv_2611_05981.LocalTime
