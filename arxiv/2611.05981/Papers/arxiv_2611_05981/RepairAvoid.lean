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

public import Papers.arxiv_2611_05981.RepairTreeView
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous set avoidance for Lemma 3.3

A collection of complete trees with bounded overlap suffices for all
subformulas and all small avoided sets. Deleting occurrences first prunes
each tree and then reindexes its remaining clauses by an injection. We use
the original sets of tree variables for counting roots lost to avoidance.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n m l k : ℕ} {F : Formula n m} {G : Formula n l} {z : Assignment n}
  {S R : Multiset (RandomClause n k)}

/-- Pull an entire tree back through a relabeling of its clause set, when
the image of the relabeling is precisely the subformula. -/
theorem tree_reindex (e : Fin m ↪ Fin l) (he : ∀ j, F j = G (e j))
    (T : ForcingTree G (univ.map e) z) (hc : T.Complete) :
    ∃ U : ForcingTree F univ z, U.root = T.root ∧ U.Complete ∧ U.vars = T.vars := by
  let A := univ.filter fun j ↦ e j ∈ T.clauses
  have ha (j) (hj : j ∈ A) : e j ∈ T.clauses := (mem_filter.mp hj).2
  let U : ForcingTree F univ z :=
    { vars := T.vars
      clauses := A
      root := T.root
      parent := T.parent ∘ e
      child := T.child ∘ e
      level := T.level
      root_mem := T.root_mem
      level_root := T.level_root
      clauses_sub := subset_univ _
      parent_mem := fun j hj ↦ T.parent_mem _ (ha j hj)
      child_mem := fun j hj ↦ T.child_mem _ (ha j hj)
      forces := fun j hj ↦ (he j).symm ▸ T.forces _ (ha j hj)
      incident := fun j hj ↦ (he j).symm ▸ T.incident _ (ha j hj)
      level_child := fun j hj ↦ T.level_child _ (ha j hj)
      incoming := by
        intro v hv hne
        obtain ⟨i, ⟨hi, hv'⟩, huni⟩ := T.incoming v hv hne
        obtain ⟨j, hj, rfl⟩ := mem_map.mp (T.clauses_sub hi)
        exact ⟨j, ⟨mem_filter.mpr ⟨hj, hi⟩, hv'⟩, fun t ht ↦
          e.injective (huni (e t) ⟨ha t ht.1, ht.2⟩)⟩ }
  refine ⟨U, rfl, ?_, rfl⟩
  intro v hv j hj hf
  exact mem_filter.mpr ⟨hj, hc v hv (e j) (mem_map.mpr ⟨j, hj, rfl⟩) (he j ▸ hf)⟩

/-- Repeated occurrences can be deleted without losing a complete tree's root. -/
theorem subsample_tree (h : R ≤ S) (T : ForcingTree (drawFormula (indexed S)) univ z)
    (hc : T.Complete) :
    ∃ U : ForcingTree (drawFormula (indexed R)) univ z,
      U.root = T.root ∧ U.Complete ∧ U.vars ⊆ T.vars := by
  obtain ⟨e, he⟩ := embedding_of_bag_le ((bag_indexed R).le.trans (h.trans (bag_indexed S).ge))
  obtain ⟨V, hv, hr, hu, _⟩ := T.prune hc (subset_univ (univ.map e))
  obtain ⟨U, hr', hc', hu'⟩ := tree_reindex e
    (F := drawFormula (indexed R)) (G := drawFormula (indexed S))
    (fun j ↦ congrArg drawClause (he j)) V hv
  exact ⟨U, hr'.trans hr, hc', hu' ▸ hu⟩

/-- At least three quarters of the roots admit small complete trees. The
sets `A v` enclose their variables, and no variable lies in too many such sets. -/
@[expose] def TreePacking (z : Assignment n) (S : Multiset (RandomClause n k)) : Prop :=
  ∃ (U : Finset (Fin n)) (A : Fin n → Finset (Fin n)), 3 * (n : ℝ) / 4 ≤ U.card ∧
    (∀ v ∈ U, ∃ T : ForcingTree (drawFormula (indexed S)) univ z, T.root = v ∧
      T.Complete ∧ (T.vars.card : ℝ) ≤ Real.log k ^ 6 ∧ T.vars ⊆ A v) ∧
    (∀ i, (U.filter fun v ↦ i ∈ A v).card ≤ k ^ (2 * ⌈Real.log k ^ 6⌉₊))

/-- The same enclosures still suffice after deleting any occurrences. -/
theorem TreePacking.mono (h : TreePacking z S) (hs : R ≤ S) : TreePacking z R := by
  obtain ⟨U, A, hu, ht, hd⟩ := h
  refine ⟨U, A, hu, ?_, hd⟩
  intro v hv
  obtain ⟨T, hr, hc, hsize, hsub⟩ := ht v hv
  obtain ⟨V, hr', hc', hsub'⟩ := subsample_tree hs T hc
  exact ⟨V, hr'.trans hr, hc', (Nat.cast_le.mpr (card_le_card hsub')).trans hsize,
    hsub'.trans hsub⟩

/-- Set-avoidance step of Lemma 3.3. The same initial packing works
simultaneously for all subformulas and all avoided sets in the range. -/
theorem TreePacking.avoid_all (h : TreePacking z S) (I : Finset (Fin S.toList.length))
    (B : Finset (Fin n)) (hb : (B.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈Real.log k ^ 6⌉₊))) :
    ∃ U : Finset (Fin n), (n : ℝ) / 2 ≤ U.card ∧
      ∀ v ∈ U, ∃ T : ForcingTree (drawFormula (indexed S)) I z,
        T.root = v ∧ T.Complete ∧ (T.vars.card : ℝ) ≤ Real.log k ^ 6 ∧ Disjoint T.vars B := by
  obtain ⟨U, A, hu, ht, hd⟩ := h
  let L := B.biUnion fun i ↦ U.filter fun v ↦ i ∈ A v
  have hl : L.card ≤ B.card * k ^ (2 * ⌈Real.log k ^ 6⌉₊) :=
    card_biUnion_le_card_mul _ _ _ fun i _ ↦ hd i
  have hq : 0 < (k : ℝ) ^ (2 * ⌈Real.log k ^ 6⌉₊) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · positivity
  rw [le_div_iff₀ (by positivity)] at hb
  have hl' := (Nat.cast_le (α := ℝ)).mpr hl
  rw [Nat.cast_mul, Nat.cast_pow] at hl'
  refine ⟨U \ L, ?_, ?_⟩
  · have he : U.card ≤ (U \ L).card + L.card := by
      refine le_trans (card_le_card (show U ⊆ U \ L ∪ L from ?_)) (card_union_le _ _)
      exact fun v hv ↦ mem_union.mpr (or_iff_not_imp_right.mpr fun hn ↦ mem_sdiff.mpr ⟨hv, hn⟩)
    have he' := (Nat.cast_le (α := ℝ)).mpr he
    rw [Nat.cast_add] at he'
    linarith only [hu, hl', hb, he', Nat.cast_nonneg (α := ℝ) n]
  · intro v hv
    obtain ⟨hv', hn⟩ := mem_sdiff.mp hv
    obtain ⟨T, hr, hc, hs, hsub⟩ := ht v hv'
    obtain ⟨V, hc', hr', hvsub, _⟩ := T.prune hc (subset_univ I)
    refine ⟨V, hr'.trans hr, hc', (Nat.cast_le.mpr (card_le_card hvsub)).trans hs, ?_⟩
    exact disjoint_left.mpr fun i hi hi' ↦ hn (mem_biUnion.mpr
      ⟨i, hi', mem_filter.mpr ⟨hv', hsub (hvsub hi)⟩⟩)

/-- The reduced sample used in Lemma 7.11(i) has at most half its roots unavailable. -/
theorem TreePacking.avoid (h : TreePacking z S) (B : Finset (Fin n))
    (hb : (B.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈Real.log k ^ 6⌉₊))) :
    ((unavailable z B S).card : ℝ) ≤ (n : ℝ) / 2 := by
  classical
  have hred : reduced z B S ≤ S := Multiset.filter_le _ _
  obtain ⟨U, hu, ht⟩ := (h.mono hred).avoid_all univ B hb
  have hd : Disjoint U (unavailable z B S) :=
    disjoint_left.mpr fun v hv hv' ↦ (mem_filter.mp hv').2 (ht v hv)
  have hc := card_le_univ (U ∪ unavailable z B S)
  rw [card_union_of_disjoint hd, Fintype.card_fin] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc'
  linarith only [hu, hc']

end

end Papers.arxiv_2611_05981.LocalRepair
