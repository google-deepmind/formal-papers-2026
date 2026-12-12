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

public import Papers.arxiv_2611_05981.RepairCounts
public import Papers.arxiv_2611_05981.RepairSize
import Mathlib.Tactic.Linarith

/-!
# Counting associated clauses and controlling the repair set

Every retained tree has a distinct associated clause. When that clause
forces a variable, the variable lies outside every retained tree, since
completeness would otherwise assign the clause twice. The remaining
associated clauses are either exceptional or controlled by the weighted
link estimate of Lemma 7.11.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)} {s : State F I x} {ρ : ℝ}

/-- Each current tree contributes exactly as many assigned clauses as variables. -/
theorem Valid.assigned_card (h : Valid s W k) : s.assigned.card = s.trees.card := by
  rw [State.assigned, State.trees, card_biUnion, card_biUnion]
  · exact sum_congr rfl fun p _ ↦ p.card_jobs
  · exact fun p hp q hq ↦ h.disjoint_vars p hp q hq
  · exact fun p hp q hq ↦ h.disjoint_jobs p hp q hq

/-- Each tree has at most the permitted number of variables. -/
theorem Valid.forest_bound (h : Valid s W k) :
    (s.U.card : ℝ) ≤ (s.U \ s.trees).card + Real.log k ^ 6 * s.forest.card := by
  have hm : (s.trees.card : ℝ) ≤ Real.log k ^ 6 * s.forest.card := by
    unfold State.trees
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun p hp ↦ show (p.tree.vars.card : ℝ) ≤ Real.log k ^ 6
      from h.small p hp)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have he : ((s.U \ s.trees).card : ℝ) + s.trees.card = s.U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h.trees
  linarith only [hm, he]

private theorem distinct_associated (h : Valid s W k) :
    Set.InjOn (fun p : Piece F I x ↦ p.job) (↑s.forest) := by
  intro p hp q hq he
  by_contra hn
  exact disjoint_left.mp (h.disjoint_jobs p hp q hq hn) (mem_insert_self _ _)
    (mem_insert.mpr (Or.inl he))

private theorem forcing_outside (h : Valid s W k) {p : Piece F I x} (hp : p ∈ s.forest)
    (hi : p.job ∈ forcing F I x) : sat (F p.job) x ⊆ s.U \ s.trees := by
  intro v hv
  have hu := h.covered p.job (mem_union_left _ (mem_biUnion.mpr
    ⟨p, hp, mem_insert_self _ _⟩)) hv
  refine mem_sdiff.mpr ⟨hu, ?_⟩
  intro ht
  obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp ht
  obtain ⟨hi, hf⟩ := mem_filter.mp hi
  obtain ⟨w, hw⟩ := card_eq_one.mp hf
  rw [hw, mem_singleton] at hv
  have hc := q.complete v hvq p.job hi (by rw [hv]; exact hw)
  by_cases he : p = q
  · subst q
    exact p.outside hc
  exact disjoint_left.mp (h.disjoint_jobs p hp q hq he) (mem_insert_self _ _)
    (mem_insert_of_mem hc)

/-- Count the tree associations by their distinct clause indices. -/
theorem Valid.association_bound (h : Valid s W k) (hx : Satisfies F I x)
    {B : Finset (Fin n)} (hB : s.U \ s.trees ⊆ B) :
    s.forest.card ≤ (forcedIn F I x B).card + (s.assigned ∩ multi F x).card +
      (exceptional F I x).card := by
  have hsub : s.forest.image Piece.job ⊆
      forcedIn F I x B ∪ (s.assigned ∩ multi F x) ∪ exceptional F I x := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    rcases classify hx p.job with hf | hm | he
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨hf, (forcing_outside h hp hf).trans hB⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨mem_biUnion.mpr ⟨p, hp, mem_insert_self _ _⟩, hm⟩))
    · exact mem_union_right _ he
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injOn (distinct_associated h)] at hle
  exact hle.trans (Nat.add_le_add_right (card_union_le _ _) _)

private theorem assigned_link (h : Valid s W k) {j : Fin m} (hj : j ∈ s.assigned)
    {A : Finset (Fin m)} (ha : j ∈ A) : j ∈ links F x A s.U := by
  refine mem_filter.mpr ⟨ha, h.covered j (mem_union_left _ hj), ?_⟩
  obtain ⟨p, hp, hj⟩ := mem_biUnion.mp hj
  exact ⟨p.rep j, h.trees (mem_biUnion.mpr ⟨p, hp, p.rep_mem hj⟩),
    p.rep_incident hj, p.rep_false hj⟩

/-- Count assigned clauses once, and multi-true assigned clauses a second time. -/
theorem Valid.link_bound (h : Valid s W k) (hx : Satisfies F I x) :
    s.assigned.card + (s.assigned ∩ multi F x).card ≤
      (links F x (forcing F I x) s.U).card + 2 * (links F x (multi F x) s.U).card +
        (exceptional F I x).card := by
  have hs : s.assigned ⊆ links F x (forcing F I x) s.U ∪ links F x (multi F x) s.U ∪
      exceptional F I x := by
    intro j hj
    rcases classify hx j with hf | hm | he
    · exact mem_union_left _ (mem_union_left _ (assigned_link h hj hf))
    · exact mem_union_left _ (mem_union_right _ (assigned_link h hj hm))
    · exact mem_union_right _ he
  have hm : s.assigned ∩ multi F x ⊆ links F x (multi F x) s.U := by
    intro j hj
    exact assigned_link h (mem_inter.mp hj).1 (mem_inter.mp hj).2
  have hle := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have hle' := card_le_card hm
  omega

/-- Lemma 7.12 at a completed stage. The hypotheses on `R` and `J` express
the history of tree removals and the absence of an available tree at each
matching insertion. All remaining bounds use just the current forest. -/
theorem Valid.size (h : Valid s W k) (hb : SizeBounds n k ρ) (hx : Satisfies F I x)
    (hs : SmallSets F I x k ρ) (he : ((exceptional F I x).card : ℝ) ≤ ρ ^ 4 * n)
    (hw : 2 * (W.card : ℝ) ≤ ρ ^ 2 * n) (hu : (s.U.card : ℝ) ≤ ρ * n)
    (hr : ((s.U \ s.trees).card : ℝ) ≤ W.card + 4 * Real.log k ^ 6 * s.J.card)
    (hj : (s.J.card : ℝ) ≤ ρ ^ 4 * n + (noTree F I x k s.U).card) :
    8 * ρ * s.U.card ≤ 4 * W.card + ρ ^ 3 * n ∧ (s.U.card : ℝ) < ρ * n / 4 := by
  have hR := (Nat.cast_le.mpr (card_le_card (sdiff_subset (s := s.U) (t := s.trees)))).trans hu
  obtain ⟨B, hB, hBmin, hBmax, hBcard⟩ := hb.enlarge _ hR
  refine hb.finish (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw h.forest_bound
    (F := (forcedIn F I x B).card) (A := (s.assigned ∩ multi F x).card)
    ?_ ?_ ?_ hr hj (hs.blocked s.U hu)
  · have ht := Nat.cast_le (α := ℝ) |>.mpr (h.association_bound hx hB)
    rw [Nat.cast_add, Nat.cast_add] at ht
    exact ht.trans (add_le_add le_rfl he)
  · exact (hs.force B hBmin hBmax).trans
      (mul_le_mul_of_nonneg_left hBcard (by positivity))
  · refine hb.multi (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_ (fun hmin ↦ hs.link s.U hmin hu)
    · apply Nat.cast_le.mpr
      refine (card_le_card inter_subset_left).trans ?_
      rw [h.assigned_card]
      exact card_le_card h.trees
    · have ht := Nat.cast_le (α := ℝ) |>.mpr (h.link_bound hx)
      rw [h.assigned_card, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat] at ht
      have hsum : ((s.U \ s.trees).card : ℝ) + s.trees.card = s.U.card := by
        exact_mod_cast card_sdiff_add_card_eq_card h.trees
      linarith only [ht, he, hsum]

end

end Papers.arxiv_2611_05981.LocalRepair
