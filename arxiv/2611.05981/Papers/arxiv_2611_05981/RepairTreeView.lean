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

public import Papers.arxiv_2611_05981.RepairBlockedView
public import Papers.arxiv_2611_05981.RepairBlockedDeletion

/-!
# Small trees and deletion in Lemma 7.11(i)

Filter out clauses whose true literals are confined to the avoided set.
Restoring these clauses cannot introduce any new obligation for a tree
disjoint from this set. The matching of the remaining clauses preserves
their occurrence indices up to an injection, including repeated clauses.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n m l k : ℕ} {F : Formula n m} {G : Formula n l} {J : Finset (Fin l)}
  {x y : Assignment n} {B D : Finset (Fin n)}

/-- Transfer the available roots across an embedding that preserves all
true literals and covers every retained clause with a true literal outside `B`. -/
theorem AvailableRoots.transfer (hd : AvailableRoots F univ x k B D) (e : Fin m ↪ Fin l)
    (hmem : ∀ i, e i ∈ J) (hvars : ∀ i, (F i).vars = (G (e i)).vars)
    (hsat : ∀ i, sat (F i) x = sat (G (e i)) y)
    (hcov : ∀ j ∈ J, ¬ sat (G j) y ⊆ B → ∃ i, e i = j) :
    AvailableRoots G J y k B D := by
  intro v hv
  obtain ⟨T, hr, hc, hs, hb⟩ := hd v hv
  let p := Function.extend e T.parent (fun _ ↦ v)
  let c := Function.extend e T.child (fun _ ↦ v)
  have hp (i : Fin m) : p (e i) = T.parent i := e.injective.extend_apply _ _ _
  have hch (i : Fin m) : c (e i) = T.child i := e.injective.extend_apply _ _ _
  let U : ForcingTree G J y :=
    { vars := T.vars
      clauses := T.clauses.map e
      root := T.root
      parent := p
      child := c
      level := T.level
      root_mem := T.root_mem
      level_root := T.level_root
      clauses_sub := by
        intro j hj
        obtain ⟨i, _, rfl⟩ := mem_map.mp hj
        exact hmem _
      parent_mem := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        rw [hp]
        exact T.parent_mem _ hi
      child_mem := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        rw [hch]
        exact T.child_mem _ hi
      forces := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        rw [Forces, hp, ← hsat]
        exact T.forces _ hi
      incident := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        rw [hch, ← hvars]
        exact T.incident _ hi
      level_child := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        rw [hch, hp]
        exact T.level_child _ hi
      incoming := by
        intro u hu hne
        obtain ⟨i, ⟨hi, he⟩, huni⟩ := T.incoming u hu hne
        refine ⟨e i, ⟨mem_map.mpr ⟨i, hi, rfl⟩, (hch i).trans he⟩, ?_⟩
        rintro j ⟨hj, hj'⟩
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hj
        exact congrArg e (huni t ⟨ht, (hch t).symm.trans hj'⟩) }
  refine ⟨U, hr, ?_, hs, hb⟩
  intro u hu j hj hf
  have hn : ¬ sat (G j) y ⊆ B := by
    intro ha
    exact disjoint_left.mp hb hu (ha (hf.symm ▸ mem_singleton_self _))
  obtain ⟨i, rfl⟩ := hcov j hj hn
  exact mem_map.mpr ⟨i, hc u hu i (mem_univ _) ((hsat i).trans hf), rfl⟩

/-- Retain only clauses with a true literal outside the avoided set. -/
@[expose] def reduced (a : Assignment n) (B : Finset (Fin n))
    (S : Multiset (RandomClause n k)) :=
  S.filter (fun c ↦ ¬ sat (drawClause c) a ⊆ B)

open scoped Classical in
/-- Variables without a small complete tree disjoint from `B`, measured
using only the reduced sample. -/
@[expose] noncomputable def unavailable (a : Assignment n) (B : Finset (Fin n))
    (S : Multiset (RandomClause n k)) :=
  univ.filter fun v ↦ ¬∃ T : ForcingTree (drawFormula (indexed (reduced a B S))) univ a,
    T.root = v ∧ T.Complete ∧ (T.vars.card : ℝ) ≤ Real.log k ^ 6 ∧ Disjoint T.vars B

/-- The forbidden roots are unchanged when any marked clause is inserted. -/
theorem unavailable_stable (a : Assignment n) (B : Finset (Fin n)) :
    StableRoots a B (k := k) (unavailable a B) := by
  intro S c h
  have hr : reduced a B ({c} + S) = reduced a B S := by
    simp [reduced, h]
  unfold unavailable
  rw [hr]
  exact ⟨le_rfl, rfl⟩

private theorem reduced_available (a : Assignment n) (B : Finset (Fin n))
    (S : Multiset (RandomClause n k)) :
    AvailableRoots (drawFormula (indexed (reduced a B S))) univ a k B (unavailable a B S) := by
  classical
  intro v hv
  by_contra h
  exact hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- The injection of the filtered sample covers exactly the selected occurrences. -/
theorem filtered_embedding (S : Multiset (RandomClause n k)) (d : FormulaDraw n k m)
    (hd : bag d = S) (P : RandomClause n k → Prop) [DecidablePred P] :
    ∃ e : Fin (S.filter P).toList.length ↪ Fin m,
      (∀ i, indexed (S.filter P) i = d (e i)) ∧ (∀ i, P (d (e i))) ∧
      (∀ j, P (d j) → ∃ i, e i = j) := by
  obtain ⟨e, he⟩ := embedding_of_bag_le ((bag_indexed (S.filter P)).le.trans
    ((Multiset.filter_le P S).trans hd.ge))
  have hp (i) : P (d (e i)) := by
    rw [← he]
    exact (Multiset.mem_filter.mp ((indexed_mem _ _).mpr ⟨i, mem_univ _, rfl⟩)).2
  refine ⟨e, he, hp, ?_⟩
  have eq : univ.map e = univ.filter fun j ↦ P (d j) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _, hp i⟩
    · rw [card_map, card_fin, Multiset.length_toList, ← Multiset.countP_eq_card_filter,
        ← countP_bag, hd]
  intro j hj
  have hm : j ∈ univ.map e := eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hj⟩
  obtain ⟨i, _, hi⟩ := mem_map.mp hm
  exact ⟨i, hi⟩

/-- The full retained formula at the endpoint has all the roots that the
reduced, retagged sample certifies. -/
theorem view_available (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (B : Finset (Fin n)) :
    AvailableRoots (drawFormula (indexed S)) (kept S z) y k B
      (unavailable a B (view a z y S)) := by
  let d := fun j ↦ retag a z y (indexed S j)
  have hd : bag d = view a z y S := by
    unfold d
    rw [← view_bag, bag_indexed]
  obtain ⟨e, he, hp, hcov⟩ := filtered_embedding _ d hd (fun c ↦ ¬ sat (drawClause c) a ⊆ B)
  have hj (i) : (sat (drawClause (indexed S (e i))) z).Nonempty := by
    by_contra h
    apply hp i
    rw [show d (e i) = retag a z y (indexed S (e i)) from rfl, sat_retag, ite_eq_right h]
    exact empty_subset _
  refine (reduced_available a B (view a z y S)).transfer e
    (fun i ↦ mem_filter.mpr ⟨mem_univ _, hj i⟩) ?_ ?_ ?_
  · intro i
    exact (congrArg (fun c ↦ (drawClause c).vars) (he i)).trans (vars_retag a z y _)
  · intro i
    refine (congrArg (fun c ↦ sat (drawClause c) a) (he i)).trans ?_
    unfold d
    rw [sat_retag, ite_eq_left (hj i)]
    rfl
  · intro j hkeep h
    apply hcov j
    unfold d
    rw [sat_retag, ite_eq_left (mem_filter.mp hkeep).2]
    exact h

/-- General bound for Lemma 7.11(i), with arbitrary small complete trees. -/
theorem view_noTree_le (a z y : Assignment n) (S : Multiset (RandomClause n k))
    (B : Finset (Fin n)) :
    (noTree (drawFormula (indexed S)) (kept S z) y k B).card ≤
      (view a z y S).countP (blockedMark a B (unavailable a B (view a z y S))) :=
  view_noTree_of_available a z y S B _ (view_available a z y S B)

end

end Papers.arxiv_2611_05981.LocalRepair
