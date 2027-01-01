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

public import Papers.arxiv_2611_05981.CoreLargeSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Heavy vertices of intermediate flippable sets
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}
  {s : ℕ}

variable (hk : Large k) (hn : 2 * k ≤ n) (hg : Bounds k U H)
  (h : Meetings p U (k - 1)) (hh : H ⊆ U)
  (hc : (n + 1 : ℝ) ^ 2 * exp (-floorSize n k) ≤ slack n k)

include hk hn hg in
theorem meeting_small (hs : (s : ℝ) ≤ 2 * (k : ℝ) ^ 4 * A.card) :
    meetProb (U.card - 1) (k - 1) s ≤ 4 * (k : ℝ) ^ 5 * A.card / n := by
  have ht := hk.hk
  have hd := hg.degree hk hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : (0 : ℝ) < ↑(U.card - 1 : ℕ) := by exact_mod_cast (show 0 < U.card - 1 by omega)
  have hm : (n : ℝ) ≤ 2 * ↑(U.card - 1 : ℕ) := by exact_mod_cast hg.half hk hn
  refine (meet_le (by omega) hd s).trans ?_
  rw [div_le_div_iff₀ hu hp]
  exact (mul_le_mul (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le k 1)) hs
    (by positivity) (by positivity)) hm hp.le (by positivity)).trans_eq (by ring)

/-- The remaining obstruction at fixed sizes. Each vertex of A
must have every one of its surviving clauses meet the maximal set. -/
@[expose] def HeavyEntry (k : ℕ) (U H A : Finset (Fin n)) (s : ℕ) (r : Fin n → Row n) :=
  A ⊆ U \ H ∧ floorSize n k ≤ A.card ∧ (A.card : ℝ) ≤ 2 * n / (k : ℝ) ^ 13 ∧
    (s : ℝ) ≤ 2 * (k : ℝ) ^ 4 * A.card ∧ AtSize U H A A s r

include hk hn hg h hh in
theorem heavy_entry (A : Finset (Fin n)) (s : ℕ) :
    (n.choose A.card : ℝ) * (draw p).pr (HeavyEntry k U H A s) ≤
      (draw p).pr (Cell (actual n) U H) * exp (-floorSize n k) := by
  have hr := (draw p).nonneg (Cell (actual n) U H)
  by_cases he : ∃ r, HeavyEntry k U H A s r
  · obtain ⟨r, ha, hf, hh', hs, _⟩ := he
    have hp := meeting_small hk hn hg hs
    have hx := (size_plain h hh (ha.trans sdiff_subset) ha s).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
        (pow_le_pow_left₀ (meet_nonneg _ _ _) hp 2) _) hr)
    have hy := ((draw p).mono (P := HeavyEntry k U H A s)
      (fun _ he ↦ he.2.2.2.2)).trans hx
    refine (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (double_choices hk (by have := hk.hk; omega) hf hh') hr
  · rw [Dist.zero (not_exists.mp he), mul_zero]
    positivity

/-- The interval in Lemma 5.7 includes both endpoints. -/
@[expose] def Intermediate (k : ℕ) (U : Finset (Fin n)) (r : Fin n → Row n) :=
  ∃ S, Flips U r S ∧ (n : ℝ) / k ^ 13 ≤ S.card ∧ (S.card : ℝ) ≤ 2 * n / (k : ℝ) ^ 13

include hk in
theorem not_tiny (ha : (n : ℝ) / k ^ 13 ≤ S.card)
    (ht : (S.card : ℝ) < 2 * (k : ℝ) ^ 4 * cutoffSize n k A.card) :
    floorSize n k ≤ A.card := by
  by_contra! h'
  rw [cutoffSize, max_eq_right h'.le, floorSize] at ht
  have hp := hk.kpos
  have hm := ha.trans_lt ht
  have hw : 2 ≤ (k : ℝ) ^ 7 := le_trans (by linarith only [wide hk])
    (le_self_pow₀ (by linarith only [wide hk]) (by decide : (7 : ℕ) ≠ 0))
  have hs : 2 * (k : ℝ) ^ 4 * (n / (k : ℝ) ^ 24) ≤ (n : ℝ) / k ^ 13 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)]
  exact hm.not_ge hs

end

end

end Papers.arxiv_2611_05981.CoreLaw
