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

public import Papers.arxiv_2611_05981.SquareExponential

/-!
# A single signed clause acts by a square-root test
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

/-- A factor `1-s` contributes this field displacement when the root literal fails. -/
@[expose] def jump (b : Bool) (s : ℝ) :=
  if b then (1 / 2) * log (1 - s) else -(1 / 2) * log (1 - s)

theorem jump_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    jump b s = if b then log (√(1 - s)) else -log (√(1 - s)) := by
  rw [log_sqrt (sub_nonneg.mpr hs.2), jump]
  split <;> ring

namespace Form

variable (R : Form) {s : ℝ}

/-- One-clause test at an external field `t`, for a particular root sign. -/
@[expose] def clause (b : Bool) (t : ℝ) :=
  if b then R.segment (exp_pos (-t)).le (exp_pos t).le (exp_pos (-t)).le le_rfl
  else R.segment (exp_pos (-t)).le (exp_pos t).le le_rfl (exp_pos t).le

theorem clause_decreasing (b : Bool) (t : ℝ) : (R.clause b t).Decreasing := by
  cases b
  · simp only [clause, Bool.false_eq_true, ↓reduceIte, Decreasing, segment, mul_zero, zero_add]
    exact ⟨le_add_of_nonneg_left (mul_nonneg R.ha (exp_pos _).le),
      le_add_of_nonneg_left (mul_nonneg R.hc (exp_pos _).le)⟩
  simp only [clause, ↓reduceIte, Decreasing, segment, mul_zero, add_zero]
  exact ⟨le_add_of_nonneg_right (mul_nonneg R.hb (exp_pos _).le),
    le_add_of_nonneg_right (mul_nonneg R.hd (exp_pos _).le)⟩

theorem clause_zero (t s : ℝ) :
    (R.clause false t).test s =
      R.value ((1 - s) * exp (-t)) (exp t) - (1 - s) * R.field t := by
  have he := R.segment_value (exp_pos (-t)).le (exp_pos t).le le_rfl (exp_pos t).le (1 - s) s
  rw [R.zero_left (exp_pos _).le, mul_zero, add_zero,
    show (1 - s) * exp t + s * exp t = exp t by ring] at he
  simp only [clause, Bool.false_eq_true, ↓reduceIte, test, field]
  linarith only [he]

theorem clause_one (t s : ℝ) :
    (R.clause true t).test s =
      R.value (exp (-t)) ((1 - s) * exp t) - (1 - s) * R.field t := by
  have he := R.segment_value (exp_pos (-t)).le (exp_pos t).le (exp_pos (-t)).le le_rfl (1 - s) s
  rw [R.zero_right (exp_pos _).le, mul_zero, add_zero,
    show (1 - s) * exp (-t) + s * exp (-t) = exp (-t) by ring] at he
  simp only [clause, ↓reduceIte, test, field]
  linarith only [he]

theorem clause_shift (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : Bool) (t : ℝ) :
    (R.clause b t).test s =
      √(1 - s) * R.field (t + jump b s) - (1 - s) * R.field t := by
  rcases hs.2.eq_or_lt with he|he
  · rw [he, at_one, sub_self, sqrt_zero, zero_mul, zero_mul, sub_self]
  have hp := sqrt_pos.mpr (sub_pos.mpr he)
  rw [jump_eq hs, field, ← R.homogeneous hp.le]
  cases b
  · rw [clause_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, neg_add, neg_neg, exp_add, exp_neg (log _),
      exp_log hp]
    congr 2
    · rw [mul_left_comm, mul_self_sqrt (sub_nonneg.mpr hs.2), mul_comm]
    rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]
  rw [clause_one]
  simp only [↓reduceIte, neg_add, exp_add, exp_neg (log _), exp_log hp]
  congr 2
  · rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]
  rw [mul_left_comm, mul_self_sqrt (sub_nonneg.mpr hs.2), mul_comm]

end Form

end

end

end Papers.arxiv_2611_05981.Square
