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

public import Papers.arxiv_2611_05981.CoreTilt
import Mathlib.Tactic.Linarith

/-!
# Quantitative core conditions and the one-size bound
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}

/-- The two conclusions of Lemma 5.5. -/
structure Bounds (k : ℕ) (U H : Finset (Fin n)) : Prop where
  many : (1 - 3 / (2 * k * log k)) * n < (U.card : ℝ)
  few : (H.card : ℝ) * (k - 1 : ℝ) ≤ (1 - 1 / (8 * k)) * ((U.card : ℝ) - 1)

variable (hk : Large k) (hn : 2 * k ≤ n) (hg : Bounds k U H)

include hk hn hg in
theorem Bounds.half : n ≤ 2 * (U.card - 1) := by
  have hw := wide hk
  have hp := hk.kpos
  have hl := hk.hl
  have hs : 3 / (2 * k * log k) ≤ 1 / 4 := by
    have : 0 < log k := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hw, hl]
  have ht := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
  have hm : 3 * n < 4 * U.card := by exact_mod_cast
    (show 3 * (n : ℝ) < 4 * U.card by linarith only [ht, hg.many])
  have := hk.hk
  omega

include hk hn hg in
theorem Bounds.degree : k - 1 ≤ U.card - 1 := by
  have := hg.half hk hn
  omega

include hk hn hg in
theorem Bounds.row_mean (hj : J ⊆ H) (s : ℕ) :
    J.card * meetProb (U.card - 1) (k - 1) s ≤ (1 - 1 / (8 * k)) * (s : ℝ) := by
  have hd := hg.degree hk hn
  have h0 := hk.hk
  have hp : (0 : ℝ) < ↑(U.card - 1 : ℕ) := by exact_mod_cast (show 0 < U.card - 1 by omega)
  have he : (H.card : ℝ) * ↑(k - 1 : ℕ) ≤
      (1 - 1 / (8 * k)) * ↑(U.card - 1 : ℕ) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ U.card by omega),
      Nat.cast_one]
    exact hg.few
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hj) :
    (J.card : ℝ) ≤ H.card) (Nat.cast_nonneg (α := ℝ) (k - 1))
  refine le_trans (mul_le_mul_of_nonneg_left (meet_le (by omega) hd s)
    (Nat.cast_nonneg _)) ?_
  rw [← mul_div_assoc, div_le_iff₀ hp]
  exact le_trans (le_of_eq (mul_assoc _ _ _).symm)
    ((mul_le_mul_of_nonneg_right (ht.trans he) (Nat.cast_nonneg s)).trans_eq (by ring))

include hk hn hg in
theorem size_tail (h : Meetings p U (k - 1)) (hh : H ⊆ U) (ha : A ⊆ U)
    {s : ℕ} (hs : 2 * (k : ℝ) ^ 4 * A.card ≤ s) :
    (draw p).pr (AtSize U H A ∅ s) ≤ (draw p).pr (Cell (actual n) U H) *
      exp (-(s : ℝ) / (k : ℝ) ^ 3) := by
  let z := 1 / (32 * (k : ℝ))
  have hb := size_moment h hh ha (empty_subset _) s z
  have ht := tail_bound hk (Nat.cast_nonneg s) hs (meet_nonneg _ _ _) (meet_le_one h.width _)
    (hg.row_mean hk hn (J := H \ A) sdiff_subset s)
  simp only [card_empty, pow_zero, mul_one, mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left ht (Dist.nonneg _ _))

end

end

end Papers.arxiv_2611_05981.CoreLaw
