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

public import Papers.arxiv_2611_05981.LooseGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single small witness from all failed candidates of an outstanding clause
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}

/-- The used set and an outstanding clause at the time of an attachment. -/
structure OpenAt (F : Formula n m) (x : Assignment n) (U : Finset (Fin n)) (c : Fin m)
    (p : Fin n) : Prop where
  parent : p ∈ U
  forces : Forces (F c) x p
  unique : ((F c).vars ∩ U).card = 1
  clean : total F U < U.card
  span : U.card ≤ forced F x U + 1

/-- A rejected candidate with at most the allowed number of variables. -/
@[expose] def rejected (k : ℕ) (F : Formula n m) (x : Assignment n)
    (U : Finset (Fin n)) (u : Fin n) :=
  ∃ T : ForcingTree F univ x, T.root = u ∧ (T.vars.card : ℝ) ≤ log k ^ 6 ∧ ¬fits F U T.vars

/-- The accounting invariant for a set of processed branches. A half unit of excess
pays for each new variable of the clause, including any later candidates already seen. -/
structure Charged (k : ℕ) (F : Formula n m) (x : Assignment n)
    (U : Finset (Fin n)) (c : Fin m) (A S : Finset (Fin n)) : Prop where
  old : U ⊆ S
  seen : A ⊆ S
  size : (S.card : ℝ) ≤ U.card + A.card * log k ^ 6
  span : S.card ≤ forced F x S + 1
  charge : 2 * S.card + ((F c).vars ∩ S).card ≤ 2 * (total F S + 1) + 1

theorem OpenAt.start (h : OpenAt F x U c p) (k : ℕ) :
    Charged k F x U c ∅ U := by
  refine ⟨Subset.refl _, empty_subset _, by simp, h.span, ?_⟩
  have := h.span
  have := forced_le F x U
  rw [h.unique]
  omega

theorem Charged.step (hs : Charged k F x U c A S) (h : OpenAt F x U c p)
    (hn : u ∉ A) (hu : u ∈ (F c).vars) (hr : rejected k F x U u) :
    ∃ W, Charged k F x U c (insert u A) W := by
  by_cases he : u ∈ S
  · exact ⟨S, hs.old, insert_subset he hs.seen,
      hs.size.trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (subset_insert _ _))) (by positivity)) _),
      hs.span, hs.charge⟩
  obtain ⟨T, rfl, ht, hb⟩ := hr
  have hd : S.card + (T.vars \ S).card = (S ∪ T.vars).card := by
    rw [add_comm, card_sdiff_add_card, union_comm]
  refine ⟨S ∪ T.vars, hs.old.trans subset_union_left,
    insert_subset (mem_union_right _ T.root_mem) (hs.seen.trans subset_union_left), ?_, ?_, ?_⟩
  · have hh : ((S ∪ T.vars).card : ℝ) ≤ (S.card : ℝ) + T.vars.card := by
      exact_mod_cast card_union_le S T.vars
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    linarith only [hh, hs.size, ht]
  · have hm := forced_gain h.forces (hs.old h.parent) he hu
    have := hs.span
    omega
  · have hm := rejected_gain h.forces h.parent hs.old he hu h.clean hb
    have hh := inter_union_count (F c).vars S T.vars
    have := hs.charge
    omega

theorem OpenAt.charge (h : OpenAt F x U c p) (ha : A ⊆ (F c).vars)
    (hr : ∀ u ∈ A, rejected k F x U u) : ∃ S, Charged k F x U c A S := by
  induction A using Finset.induction_on with
  | empty => exact ⟨U, h.start k⟩
  | @insert u A hn ih =>
    obtain ⟨S, hs⟩ := ih ((subset_insert _ _).trans ha) fun v hv ↦ hr v (mem_insert_of_mem hv)
    exact hs.step h hn (ha (mem_insert_self _ _)) (hr u (mem_insert_self _ _))

end

end

end Papers.arxiv_2611_05981.Looseness
