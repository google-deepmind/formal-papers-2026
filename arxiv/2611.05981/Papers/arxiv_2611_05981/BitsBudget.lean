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

public import Papers.arxiv_2611_05981.BitsString
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A polynomial number of fair bits on every run
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

noncomputable section

open Finset

variable {n k m T : ℕ}

theorem width_le (hk : k ≤ n) (m T : ℕ) :
    width n k m (T * n) ≤ (6 + 3 * T) * (n + m + 1) ^ 2 := by
  let N := n + m + 1
  have hn : n ≤ N := by unfold N; omega
  have hm : m ≤ N := by unfold N; omega
  have hp : 1 ≤ N := by unfold N; omega
  have hl : k ≤ N := hk.trans hn
  have h2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hp
  have ht := Nat.mul_le_mul_left T hn
  unfold width tapeExponent
  calc
    _ ≤ N ^ 2 + ((N + N) * N + (N + N) * (T * N)) +
        (N ^ 2 + T * N ^ 2 + 2 * N ^ 2) := by
      have := hp.trans h2
      have := hm.trans h2
      have := hn.trans h2
      have := ht.trans (Nat.mul_le_mul_left T h2)
      gcongr
    _ = (6 + 3 * T) * N ^ 2 := by ring

/-- The tape length has absolute exponent four, including variable k up to n. -/
theorem bits_le (hk : k ≤ n) (m T : ℕ) :
    bits n k m (T * n) ≤ 2 * (1 + T) * (7 + 3 * T) * (n + m + 1) ^ 4 := by
  let N := n + m + 1
  have hn : n ≤ N := by unfold N; omega
  have hm : m ≤ N := by unfold N; omega
  have hp : 1 ≤ N := by unfold N; omega
  have hh : N ≤ N ^ 3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have hl := (hk.trans hn).trans hh
  have ht := Nat.mul_le_mul_left T hn
  have hw : n * width n k m (T * n) ≤ N * ((6 + 3 * T) * N ^ 2) :=
    Nat.mul_le_mul hn (width_le hk m T)
  have hc : count n k m (T * n) ≤ (1 + T) * (7 + 3 * T) * N ^ 4 := by
    unfold count
    refine (Nat.add_le_add (Nat.mul_le_mul hm (Nat.add_le_add hw hl))
      (Nat.mul_le_mul ht (Nat.add_le_add hw (hp.trans hh)))).trans_eq ?_
    ring
  exact (Nat.add_le_add hc hc).trans_eq (by unfold N; ring)

end

end

end Papers.arxiv_2611_05981.FairBits
