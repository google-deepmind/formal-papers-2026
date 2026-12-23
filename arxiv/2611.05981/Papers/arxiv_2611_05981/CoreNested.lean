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

public import Papers.arxiv_2611_05981.CoreCensus
public import Papers.arxiv_2611_05981.CoreBounds
import Mathlib.Tactic.Linarith

/-!
# Recovering the random core bounds from fixed levels
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}

/-- The deviation tests are imposed only above the minimum permitted size. -/
@[expose] def Reliable (k : ℕ) (r : Fin n → Row n) :=
  ∀ s ≤ n, Enough k n s → Accurate k s r

open scoped Classical in
/-- Rows that still have support at comparison size s. -/
@[expose] def positiveRows (s : ℕ) (r : Fin n → Row n) :=
  univ \ univ.filter (fun i ↦ checkAt s 0 i (r i))

theorem positive_card (s : ℕ) (r : Fin n → Row n) :
    (positiveRows s r).card + tally (checkAt s 0) r = n := by
  rw [positiveRows, tally, card_sdiff_add_card_eq_card (subset_univ _), card_fin]

theorem positive_alive (s : ℕ) (r : Fin n → Row n) (hs : s ≤ (positiveRows s r).card) :
    positiveRows s r ⊆ core (nested n) r := by
  classical
  apply Alive.sub
  intro i hi
  have hv := (mem_sdiff.mp hi).1
  have hh : ¬checkAt s 0 i (r i) :=
    fun he ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
  exact lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr hh)
    ((r i).mono (segment_mono i (Nat.sub_le_sub_right hs _)))

theorem Reliable.enough (hk : Large k) (h : Reliable k r) :
    Enough k n (core (nested n) r).card := by
  let s := ⌈(1 - fraction k) * n⌉₊
  have hs : s ≤ n := Nat.ceil_le.mpr
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ (fraction_pos hk).le))
  have hb : Enough k n s := Nat.le_ceil _
  have hl := (h s hs hb).1
  have ht : ((positiveRows s r).card : ℝ) + tally (checkAt s 0) r = n :=
    by exact_mod_cast positive_card s r
  have hu : s ≤ (positiveRows s r).card := Nat.ceil_le.mpr (by linarith only [hl, ht])
  exact (show (1 - fraction k) * n ≤ (s : ℝ) from hb).trans
    (Nat.cast_le.mpr (hu.trans (card_le_card (positive_alive s r hu))))

theorem nested_single_le (r : Fin n → Row n) :
    (single (nested n) r).card ≤ tally (checkAt (core (nested n) r).card 1) r := by
  classical
  exact card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

theorem Reliable.bounds (hk : Large k) (hn : 8 * k ≤ n) (h : Reliable k r) :
    Bounds k (core (nested n) r) (single (nested n) r) := by
  have he := h.enough hk
  have hs := h _ ((card_le_univ _).trans_eq (Fintype.card_fin _)) he
  refine ⟨enough_many hk (by have := hk.hk; omega) he, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (nested_single_le r))
    (by linarith only [wide hk] : (0 : ℝ) ≤ k - 1)).trans (enough_few hk hn he hs)

end

end

end Papers.arxiv_2611_05981.CoreLaw
