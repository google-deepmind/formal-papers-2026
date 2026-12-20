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

public import Papers.arxiv_2611_05981.CoreRates
import Mathlib.Tactic.Linarith

/-!
# A meeting probability without replacement
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open scoped NNReal

variable {N d s t n : ℕ}

/-- Chance that a uniform d-set out of N meets a fixed s-set. -/
@[expose] def meetProb (N d s : ℕ) :=
  ((N.choose d : ℝ) - (↑((N - s).choose d) : ℝ)) / N.choose d

theorem meet_nonneg (N d s : ℕ) : 0 ≤ meetProb N d s :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le _ _))))
    (by positivity)

theorem meet_le_one (hd : d ≤ N) (s : ℕ) : meetProb N d s ≤ 1 := by
  have hn : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hd
  rw [meetProb, div_le_iff₀ hn, one_mul]
  exact sub_le_self _ (by positivity)

theorem meet_mono (N d : ℕ) : Monotone (meetProb N d) := by
  intro s t h
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr (Nat.choose_le_choose d (Nat.sub_le_sub_left h N))) _)
    (by positivity)

theorem choose_diff (N d s : ℕ) :
    N.choose (d + 1) ≤ (N - s).choose (d + 1) + s * (N - 1).choose d := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases h : s < N
    · have he : (N - s).choose (d + 1) =
          (N - (s + 1)).choose d + (N - (s + 1)).choose (d + 1) := by
        rw [show N - s = (N - (s + 1)).succ by omega, Nat.choose_succ_succ]
      have hl := Nat.choose_le_choose d (show N - (s + 1) ≤ N - 1 by omega)
      rw [Nat.succ_mul]
      omega
    · rw [show N - (s + 1) = N - s by omega, Nat.succ_mul]
      omega

theorem meet_le (hd : 0 < d) (h : d ≤ N) (s : ℕ) :
    meetProb N d s ≤ (d : ℝ) * s / N := by
  obtain _ | d := d
  · contradiction
  obtain _ | N := N
  · omega
  have hp : (0 : ℝ) < (N + 1).choose (d + 1) := by exact_mod_cast Nat.choose_pos h
  have hh : (0 : ℝ) < ↑(N + 1 : ℕ) := by positivity
  have he : (↑(N + 1 : ℕ) : ℝ) * N.choose d =
      ((N + 1).choose (d + 1) : ℝ) * ↑(d + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N d
  have hl : ((N + 1).choose (d + 1) : ℝ) ≤
      ↑((N + 1 - s).choose (d + 1)) + (s : ℝ) * N.choose d := by
    exact_mod_cast choose_diff (N + 1) d s
  rw [meetProb, div_le_div_iff₀ hp hh]
  calc
    _ ≤ (s : ℝ) * N.choose d * ↑(N + 1 : ℕ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hl]) hh.le
    _ = _ := by
      rw [mul_assoc, mul_comm (↑(N.choose d) : ℝ), he]
      ring

theorem mean_diff (h : d ≤ N) (n : ℕ) (a : ℝ≥0) (s : ℕ) :
    mean n d a N - mean n d a (N - s) = meetProb N d s * mean n d a N := by
  have hp : (N.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  unfold mean meetProb
  rw [← sub_mul, ← mul_assoc, div_mul_cancel₀ _ hp]

end

end

end Papers.arxiv_2611_05981.CoreLaw
