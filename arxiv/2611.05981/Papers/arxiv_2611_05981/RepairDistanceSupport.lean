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

public import Papers.arxiv_2611_05981.RepairDistance
public import Papers.arxiv_2611_05981.RepairFailure

/-!
# Retained subformula in the proof of Lemma 7.13

When the two endpoints used in Lemma 7.1 coincide, the auxiliary clauses
are all falsified by that endpoint. The retained occurrences therefore
match the original clauses bijectively. This lets us use the same repair
estimates with the original occurrence indices.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread Escape

variable {n k m l : ℕ} {F : Formula n m} {G : Formula n l} {J : Finset (Fin l)}
  {x : Assignment n} {ρ : ℝ}

private theorem pull_piece (e : Fin m ↪ Fin l) (he : ∀ i, F i = G (e i))
    (hm : ∀ i, e i ∈ J) (hcov : ∀ j ∈ J, ∃ i, e i = j)
    (p : Piece G J x) (j : Fin m) (hj : p.job = e j) :
    ∃ q : Piece F univ x, q.job = j ∧ q.tree.vars = p.tree.vars := by
  let T : ForcingTree F univ x :=
    { vars := p.tree.vars
      clauses := p.tree.clauses.preimage e e.injective.injOn
      root := p.tree.root
      parent := p.tree.parent ∘ e
      child := p.tree.child ∘ e
      level := p.tree.level
      root_mem := p.tree.root_mem
      level_root := p.tree.level_root
      clauses_sub := subset_univ _
      parent_mem := fun _ hi ↦ p.tree.parent_mem _ (mem_preimage.mp hi)
      child_mem := fun _ hi ↦ p.tree.child_mem _ (mem_preimage.mp hi)
      forces := fun i hi ↦ by rw [he]; exact p.tree.forces _ (mem_preimage.mp hi)
      incident := fun i hi ↦ by rw [he]; exact p.tree.incident _ (mem_preimage.mp hi)
      level_child := fun _ hi ↦ p.tree.level_child _ (mem_preimage.mp hi)
      incoming := by
        intro v hv hn
        obtain ⟨a, ⟨ha, hc⟩, hu⟩ := p.tree.incoming v hv hn
        obtain ⟨b, rfl⟩ := hcov _ (p.tree.clauses_sub ha)
        refine ⟨b, ⟨mem_preimage.mpr ha, hc⟩, fun i hi ↦ ?_⟩
        exact e.injective (hu _ ⟨mem_preimage.mp hi.1, hi.2⟩) }
  refine ⟨⟨T, j, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro v hv i _ hf
    rw [he] at hf
    change i ∈ p.tree.clauses.preimage e e.injective.injOn
    rw [mem_preimage]
    exact p.complete v hv _ (hm i) hf
  · rw [he, ← hj]
    exact p.incident
  · rw [he, ← hj]
    exact p.false_root
  · change j ∉ p.tree.clauses.preimage e e.injective.injOn
    rw [mem_preimage, ← hj]
    exact p.outside

/-- Delete all added clauses outside the retained subformula. -/
theorem SmallSets.restrict (h : SmallSets G J x k ρ) (e : Fin m ↪ Fin l)
    (he : ∀ i, F i = G (e i)) (hm : ∀ i, e i ∈ J) (hcov : ∀ j ∈ J, ∃ i, e i = j) :
    SmallSets F univ x k ρ := by
  classical
  constructor
  · intro B hb
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card_of_injOn e
      (fun i hi ↦ ?_) e.injective.injOn)) (h.blocked B hb)
    obtain ⟨hi, ht, hn⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨?_, by rwa [← he], ?_⟩
    · simpa [forcing, multi, hm, he] using hi
    · rintro ⟨p, hp, hs, hd⟩
      obtain ⟨q, hj, hq⟩ := pull_piece e he hm hcov p i hp
      exact hn ⟨q, hj, by rwa [Piece.Small, hq], by rwa [hq]⟩
  · intro B hl hu
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn e
      (fun i hi ↦ ?_) e.injective.injOn)) (h.force B hl hu)
    simpa [forcedIn, forcing, hm, he] using hi
  · intro B hl hu
    refine lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr (card_le_card_of_injOn e
      (fun i hi ↦ ?_) e.injective.injOn)) (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card_of_injOn e (fun i hi ↦ ?_) e.injective.injOn))
        (by norm_num))) (h.link B hl hu)
    · simpa [links, forcing, hm, he] using hi
    · simpa [links, multi, he] using hi

private theorem bag_card (d : FormulaDraw n k m) : (bag d).card = m := by
  let f : Multiset (RandomClause n k) →+ ℕ :=
    { toFun := Multiset.card
      map_zero' := Multiset.card_zero
      map_add' := Multiset.card_add }
  change f (∑ i, {d i}) = m
  rw [map_sum]
  change (∑ i, Multiset.card {d i}) = m
  simp

private theorem extra_not_sat (a : FormulaDraw n k m) (x : Assignment n)
    {c : RandomClause n k} (hc : c ∈ Augmentation.retained (both x x) a) :
    ¬(sat (drawClause c) x).Nonempty := by
  obtain ⟨i, _, h⟩ := Multiset.mem_sum.mp hc
  split at h
  · simp at h
  · next hi =>
    obtain rfl := Multiset.mem_singleton.mp h
    intro hs
    let d : FormulaDraw n k 1 := fun _ ↦ a i
    have hx : x ∈ drawSolutions d := mem_solutions.mpr fun _ _ ↦ hs
    exact hi ((both_iff x x d).mpr ⟨hx, hx⟩ 0)

/-- On the diagonal of the two-endpoint conditioning in Lemma 7.1,
the original clauses are exactly the retained occurrences. -/
theorem small_of_augmented (d a : FormulaDraw n k m) (hx : x ∈ drawSolutions d)
    (h : SmallSets (drawFormula (indexed (augmented x x d a))) (kept (augmented x x d a) x)
      x k ρ) : SmallSets (drawFormula d) univ x k ρ := by
  let S := augmented x x d a
  let P := fun c : RandomClause n k ↦ (sat (drawClause c) x).Nonempty
  obtain ⟨e, he⟩ := embedding_of_bag_le (d := d) (a := indexed S)
    ((Multiset.le_add_right _ _).trans (bag_indexed S).ge)
  have hm (i) : e i ∈ kept S x := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← he]
    exact (mem_solutions.mp hx) i (mem_univ _)
  refine h.restrict e (fun i ↦ congrArg drawClause (he i)) hm ?_
  have hcard : (kept S x).card ≤ m := by
    change (univ.filter fun i ↦ P (indexed S i)).card ≤ _
    rw [← countP_bag P (indexed S), bag_indexed, ← bag_card d]
    unfold S augmented
    rw [Multiset.countP_add]
    have heq : (Augmentation.retained (both x x) a).countP P = 0 :=
      Multiset.countP_eq_zero.mpr fun _ hc ↦ extra_not_sat a x hc
    rw [heq, add_zero]
    exact Multiset.countP_le_card _ _
  have heq : univ.map e = kept S x := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact hm i
    · simpa only [card_map, card_fin] using hcard
  intro j hj
  obtain ⟨i, _, hi⟩ := mem_map.mp (show j ∈ univ.map e by rwa [heq])
  exact ⟨i, hi⟩

end

end Papers.arxiv_2611_05981.LocalRepair
