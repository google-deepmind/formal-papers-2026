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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Entropy of a binary split

Splitting a finite family into two parts costs at least `log 2` for each member
of the smaller part. Empty parts contribute zero.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

private theorem split_log_ordered {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) * Real.log a + (b : ℝ) * Real.log b + a * Real.log 2 ≤
      (↑(a + b) : ℝ) * Real.log (a + b : ℕ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans_le hab)
  have hsmall : (a : ℝ) * 2 ≤ ↑(a + b) := by exact_mod_cast (show a * 2 ≤ a + b by omega)
  have hbig : (b : ℝ) ≤ ↑(a + b) := Nat.cast_le.mpr (Nat.le_add_left _ _)
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hsmall) ha'.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_log hb' hbig) hb'.le
  rw [Real.log_mul ha'.ne' (by positivity)] at h₁
  rw [Nat.cast_add] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- Entropy gained by splitting a family into two classes of sizes `a` and `b`. -/
theorem split_log (a b : ℕ) :
    (a : ℝ) * Real.log a + (b : ℝ) * Real.log b + (↑(min a b) : ℝ) * Real.log 2 ≤
      (↑(a + b) : ℝ) * Real.log (a + b : ℕ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact split_log_ordered h
  · rw [min_eq_right h, Nat.add_comm a b, add_comm ((a : ℝ) * Real.log a)]
    exact split_log_ordered h

end

end Papers.arxiv_2611_05981.Escape
