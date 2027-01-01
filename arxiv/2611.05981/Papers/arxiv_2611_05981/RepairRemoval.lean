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

public import Papers.arxiv_2611_05981.RepairMove
import Mathlib.Tactic.Linarith

/-!
# Removal of trees at a pair-matching step

In Lemma 7.12 a successful pair augmentation adds two new matched variables.
Each accounts for itself and at most one tree of size at most `(log k)⁶`.
The variables of older discarded trees are already outside the surviving trees.
-/

namespace Papers.arxiv_2611_05981

open Finset in
/-- The injective matching uses exactly two variables per matched clause. -/
public theorem PairMatching.card_variables {n m : ℕ} {F : Formula n m}
    {J : Finset (Fin m)} (M : PairMatching F J) : M.variables.card = 2 * J.card := by
  have hd : Set.PairwiseDisjoint (↑J : Set (Fin m)) M.pairs := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun v hvi hvj ↦ hne (M.unique i hi j hj v hvi hvj)
  rw [PairMatching.variables, card_biUnion hd, sum_congr rfl M.size, sum_const,
    smul_eq_mul, mul_comm]

namespace LocalRepair

public section

open Finset

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)}
    {x : Assignment n} {W : Finset (Fin n)} {s : State F I x}

private def impact (s : State F I x) (v : Fin n) : Finset (Fin n) :=
  insert v ((s.forest.filter fun p ↦ v ∈ p.tree.vars).biUnion fun p ↦ p.tree.vars)

private theorem impact_card (h : Valid s W k) (hl : 1 ≤ Real.log k ^ 6) (v : Fin n) :
    ((impact s v).card : ℝ) ≤ 2 * Real.log k ^ 6 := by
  by_cases hv : v ∈ s.trees
  · obtain ⟨p, hp, hv⟩ := mem_biUnion.mp hv
    have hs : impact s v ⊆ p.tree.vars := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hv
      obtain ⟨q, hq, hu⟩ := mem_biUnion.mp hu
      obtain ⟨hq, hqv⟩ := mem_filter.mp hq
      have he : p = q := by
        by_contra hn
        exact disjoint_left.mp (h.disjoint_vars p hp q hq hn) hv hqv
      exact he.symm ▸ hu
    have hc : (p.tree.vars.card : ℝ) ≤ Real.log k ^ 6 := h.small p hp
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (by linarith)
  · have hs : impact s v ⊆ {v} := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_singleton_self _
      obtain ⟨q, hq, _⟩ := mem_biUnion.mp hu
      obtain ⟨hq, hqv⟩ := mem_filter.mp hq
      exact (hv (mem_biUnion.mpr ⟨q, hq, hqv⟩)).elim
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_singleton, Nat.cast_one]
    linarith

private theorem rest_cover (h : Valid s W k) (V : Finset (Fin n)) :
    (s.U ∪ V) \ ((s.forest.filter fun p ↦ Disjoint p.tree.vars V).biUnion fun p ↦ p.tree.vars) ⊆
      (s.U \ s.trees) ∪ (V \ s.M.variables).biUnion (impact s) := by
  intro v hv
  obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
  by_cases ht : v ∈ s.trees
  · obtain ⟨p, hp, hpt⟩ := mem_biUnion.mp ht
    have hhit : ¬Disjoint p.tree.vars V :=
      fun hd ↦ hn (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hd⟩, hpt⟩)
    obtain ⟨w, hw, hwV⟩ := not_disjoint_iff.mp hhit
    have hwM : w ∉ s.M.variables := disjoint_left.mp h.separate (mem_biUnion.mpr ⟨p, hp, hw⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨hwV, hwM⟩,
      mem_insert_of_mem (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hw⟩, hpt⟩)⟩)
  · by_cases hu : v ∈ s.U
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu, ht⟩)
    have hvV := (mem_union.mp hv).resolve_left hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,
      mem_sdiff.mpr ⟨hvV, fun hm ↦ hu (h.matched hm)⟩, mem_insert_self _ _⟩)

private theorem rest_bound (h : Valid s W k) (hl : 1 ≤ Real.log k ^ 6)
    {V : Finset (Fin n)} (hc : (V \ s.M.variables).card = 2) :
    (((s.U ∪ V) \
      ((s.forest.filter fun p ↦ Disjoint p.tree.vars V).biUnion fun p ↦ p.tree.vars)).card : ℝ) ≤
      ((s.U \ s.trees).card : ℝ) + 4 * Real.log k ^ 6 := by
  have hs := (card_le_card (rest_cover h V)).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_add]
  refine add_le_add le_rfl (le_trans (Nat.cast_le.mpr card_biUnion_le) ?_)
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun v _ ↦ impact_card h hl v)).trans ?_
  rw [sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

private theorem growth_bound (h : Valid s W k) {V : Finset (Fin n)}
    (hc : (V \ s.M.variables).card = 2) : ((s.U ∪ V).card : ℝ) ≤ s.U.card + 2 := by
  have hs : s.U ∪ V ⊆ s.U ∪ (V \ s.M.variables) := by
    intro v hv
    by_cases hu : v ∈ s.U
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨(mem_union.mp hv).resolve_left hu, fun hm ↦ hu (h.matched hm)⟩)
  have hb := (card_le_card hs).trans (card_union_le _ _)
  rw [hc] at hb
  exact_mod_cast hb

/-- Both augmentations retain the old image, leaving exactly two new variables. -/
theorem rematch_new {j : Fin m} (hj : s.pending j) {N : PairMatching F (insert j s.J)}
    (he : s.M.variables ⊆ N.variables) : (N.variables \ s.M.variables).card = 2 := by
  rw [card_sdiff_of_subset he, N.card_variables, s.M.card_variables, card_insert_of_notMem hj.2.2]
  omega

/-- Operation on the non-tree part of the repair set in Lemma 7.12. -/
theorem rematch_rest (h : Valid s W k) (hl : 1 ≤ Real.log k ^ 6)
    {j : Fin m} (hj : s.pending j) {N : PairMatching F (insert j s.J)}
    (he : s.M.variables ⊆ N.variables) :
    (((rematch s j N).U \ (rematch s j N).trees).card : ℝ) ≤
      ((s.U \ s.trees).card : ℝ) + 4 * Real.log k ^ 6 :=
  rest_bound h hl (rematch_new hj he)

/-- Only the two newly matched variables can be new to the repair set. -/
theorem rematch_growth (h : Valid s W k)
    {j : Fin m} (hj : s.pending j) {N : PairMatching F (insert j s.J)}
    (he : s.M.variables ⊆ N.variables) :
    ((rematch s j N).U.card : ℝ) ≤ s.U.card + 2 :=
  growth_bound h (rematch_new hj he)

variable {j : Fin m} {p : Piece F I x}

/-- A new tree does not change the non-tree part of the repair set. -/
theorem attach_rest (hf : Fits s k j p) :
    (attach s p).U \ (attach s p).trees = s.U \ s.trees := by
  rw [attach_trees]
  change (s.U ∪ p.tree.vars) \ (p.tree.vars ∪ s.trees) = _
  ext v
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hv, hn⟩
    exact ⟨hv.resolve_right (fun h ↦ hn (Or.inl h)), fun h ↦ hn (Or.inr h)⟩
  · rintro ⟨hv, hn⟩
    exact ⟨Or.inl hv, fun h ↦ hn (h.resolve_left (disjoint_left.mp hf.2.2.symm hv))⟩

/-- The size of a newly attached tree bounds the one-step growth. -/
theorem attach_growth (hf : Fits s k j p) :
    ((attach s p).U.card : ℝ) ≤ s.U.card + Real.log k ^ 6 := by
  change ((s.U ∪ p.tree.vars).card : ℝ) ≤ _
  rw [card_union_of_disjoint hf.2.2.symm, Nat.cast_add]
  exact add_le_add le_rfl hf.2.1

/-- Even a singleton tree adds its root to the repair set. -/
theorem attach_strict (hf : Fits s k j p) : s.U.card < (attach s p).U.card := by
  change s.U.card < (s.U ∪ p.tree.vars).card
  rw [card_union_of_disjoint hf.2.2.symm]
  exact Nat.lt_add_of_pos_right (card_pos.mpr ⟨_, p.tree.root_mem⟩)

end

end LocalRepair

end Papers.arxiv_2611_05981
