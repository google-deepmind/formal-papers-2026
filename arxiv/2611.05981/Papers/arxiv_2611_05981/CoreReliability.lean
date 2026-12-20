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

public import Papers.arxiv_2611_05981.CoreNested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform frequency bounds over retained sizes
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {a : ℝ≥0} {s : ℕ}

/-- Deviation cost for one count and one size. -/
@[expose] def rowTail (k n : ℕ) := exp (-(margin k ^ 2 / 8) * n)

theorem inaccurate (hk : Large k) (hn : 8 * k ≤ n)
    (hn' : (k : ℝ) ^ 3 ≤ eps k * n) (hd : k - 1 + 1 ≤ n) (ha : Supercritical k a)
    (hs : s ≤ n) (he : Enough k n s) :
    (draw (source hd a)).pr (fun r ↦ ¬Accurate k s r) ≤ rowTail k n + rowTail k n := by
  have hu := intensity hk (by omega) hn' ha he
  have hz (i : Fin n) : (source hd a i).pr (checkAt s 0 i) ≤ fraction k - margin k := by
    unfold checkAt
    rw [capped_zero hd a (segment_sub _ _), segment_card _ (Nat.sub_le_sub_right hs _)]
    exact zero_rate hk hu
  have ho (i : Fin n) : (source hd a i).pr (checkAt s 1 i) ≤ 1 / (k : ℝ) := by
    unfold checkAt
    rw [capped_one hd a (segment_sub _ _), segment_card _ (Nat.sub_le_sub_right hs _)]
    exact single_rate hk hu
  have h0 := deviation (source hd a) (checkAt s 0) hz (margin_pos hk).le (margin_le hk)
  have h1 := deviation (source hd a) (checkAt s 1) ho (margin_pos hk).le (margin_le hk)
  rw [sub_add_cancel] at h0
  refine le_trans ?_ (((draw (source hd a)).union _ _).trans (add_le_add h0 h1))
  exact (draw _).mono fun _ h ↦ or_iff_not_imp_left.mpr fun h' ↦
    le_of_not_gt fun h'' ↦ h ⟨lt_of_not_ge h', h''⟩

theorem reliable (hk : Large k) (hn : 8 * k ≤ n)
    (hn' : (k : ℝ) ^ 3 ≤ eps k * n) (hd : k - 1 + 1 ≤ n) (ha : Supercritical k a) :
    (draw (source hd a)).pr (fun r ↦ ¬Reliable k r) ≤ 2 * (n + 1 : ℝ) * rowTail k n := by
  let bad := fun s (r : Fin n → Row n) ↦ Enough k n s ∧ ¬Accurate k s r
  refine ((draw (source hd a)).cover (range (n + 1)) bad ?_).trans ?_
  · intro r h
    unfold Reliable at h
    push Not at h
    obtain ⟨s, hs, he, hh⟩ := h
    exact ⟨s, mem_range.mpr (by omega), he, hh⟩
  refine (sum_le_sum (g := fun _ ↦ rowTail k n + rowTail k n) ?_).trans_eq ?_
  · intro s hs
    by_cases he : Enough k n s
    · exact ((draw _).mono fun _ h ↦ h.2).trans
        (inaccurate hk hn hn' hd ha (Nat.le_of_lt_succ (mem_range.mp hs)) he)
    · rw [Dist.zero (fun _ h ↦ he h.1)]
      unfold rowTail
      positivity
  · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

theorem rows_absorb (hk : Large k) :
    ∀ᶠ n : ℕ in atTop, 2 * (n + 1 : ℝ) * rowTail k n ≤ slack n k := by
  have hp := hk.kpos
  have hh : (8 : ℝ) < (k : ℝ) ^ 18 :=
    lt_of_lt_of_le (by linarith only [wide hk])
      (le_self_pow₀ (by linarith only [wide hk]) (by decide : (18 : ℕ) ≠ 0))
  have hl : 1 / (k : ℝ) ^ 30 < margin k ^ 2 / 8 := by
    rw [margin]
    field_simp
    exact hh
  filter_upwards [absorb 2 (by norm_num) 1 hl] with n h
  rw [pow_one] at h
  unfold slack rowTail
  convert h using 2
  ring

end

end

end Papers.arxiv_2611_05981.CoreLaw
