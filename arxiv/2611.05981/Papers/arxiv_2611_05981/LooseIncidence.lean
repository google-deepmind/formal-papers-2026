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

public import Papers.arxiv_2611_05981.LooseBranches
import Mathlib.Tactic.Tauto

/-!
# Incidence gains under addition of a candidate branch
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}

theorem inter_union_count (A S W : Finset (Fin n)) :
    (A ∩ (S ∪ W)).card = (A ∩ S).card + (A ∩ (W \ S)).card := by
  have he : (A ∩ W) \ (A ∩ S) = A ∩ (W \ S) := by
    ext u
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [inter_union_distrib_left, union_comm, ← card_sdiff_add_card, he, add_comm]

theorem surplus_add (h : U ⊆ S) (hd : Disjoint W S) (A : Finset (Fin n)) :
    surplus (U ∪ W) A + surplus S A ≤ surplus (S ∪ W) A + surplus U A := by
  have hu : W \ U = W := sdiff_eq_self_of_disjoint (hd.mono_right h)
  have hs : W \ S = W := sdiff_eq_self_of_disjoint hd
  have hh := card_le_card (inter_subset_inter (Subset.refl A) h)
  simp only [surplus, inter_union_count, hu, hs]
  omega

theorem total_add (h : U ⊆ S) (hd : Disjoint W S) (F : Formula n m) :
    total F (U ∪ W) + total F S ≤ total F (S ∪ W) + total F U := by
  simp only [total, tally, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ surplus_add h hd _

theorem live_rise (hi : i ∈ live T S) :
    surplus S (F i).vars + 1 ≤ surplus (S ∪ T.vars) (F i).vars := by
  obtain ⟨h, hu⟩ := mem_filter.mp hi
  have he : 1 < ((F i).vars ∩ (S ∪ T.vars)).card :=
    one_lt_card.mpr ⟨T.child i,
      mem_inter.mpr ⟨T.incident i h, mem_union_right _ (T.child_mem i h)⟩, T.parent i,
      mem_inter.mpr ⟨parent_var h, mem_union_right _ (T.parent_mem i h)⟩, different h⟩
  have ht : 0 < ((F i).vars ∩ (T.vars \ S)).card := by
    apply card_pos.mpr
    rcases hu with hc | hp
    · exact ⟨_, mem_inter.mpr ⟨T.incident i h, mem_sdiff.mpr ⟨T.child_mem i h, hc⟩⟩⟩
    · exact ⟨_, mem_inter.mpr ⟨parent_var h, mem_sdiff.mpr ⟨T.parent_mem i h, hp⟩⟩⟩
  have hl := inter_union_count (F i).vars S T.vars
  unfold surplus
  omega

theorem meets (hf : Forces (F c) x p) (hp : p ∈ S) :
    0 < ((F c).vars ∩ S).card :=
  card_pos.mpr ⟨p, mem_inter.mpr ⟨(mem_sat.mp (show p ∈ sat (F c) x from
    hf.symm ▸ mem_singleton_self _)).1, hp⟩⟩

theorem tally_rise (T : ForcingTree F univ x) (hf : Forces (F c) x p) (hp : p ∈ S)
    (hi : I ⊆ J) (hc : c ∈ J) (hj : live T S ⊆ J) :
    tally F I S + ((live T S).erase c).card + ((F c).vars ∩ (T.vars \ S)).card ≤
      tally F J (S ∪ T.vars) := by
  let R := (live T S).erase c
  let a := ((F c).vars ∩ (T.vars \ S)).card
  have he : R.card = ∑ i ∈ J, if i ∈ R then 1 else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr ((erase_subset _ _).trans hj)]
    simp [R]
  have ht : a = ∑ i ∈ J, if c = i then a else 0 := by rw [sum_ite_eq, ite_eq_left hc]
  have hh : tally F I S ≤ tally F J S := tally_mono (Subset.refl _) hi
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right hh R.card) a) ?_
  rw [he, ht, tally, tally, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hci : c = i
  · subst i
    have hx := meets hf hp
    have hy := inter_union_count (F c).vars S T.vars
    simp only [R, notMem_erase, ite_false, ite_true, add_zero, surplus, a]
    omega
  · rw [ite_eq_right hci, add_zero]
    split
    · next h => exact live_rise (mem_erase.mp h).2
    · rw [add_zero]
      exact surplus_mono subset_union_left

end

end

end Papers.arxiv_2611_05981.Looseness
