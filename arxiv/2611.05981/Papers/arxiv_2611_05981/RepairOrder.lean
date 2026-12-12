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

public import Papers.arxiv_2611_05981.OriginalRegularity
public import Papers.arxiv_2611_05981.RepairCounts

/-!
# Canonical clause order for Algorithm 3

Sort the original occurrence indices by increasing scope lists, then by
their literal truth values in that order and by the subformula bit. Equal
keys use the original occurrence index as the final tie breaker. The
permutation sends new indices to old ones, including for repeated clauses.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n m k D : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x t : Assignment n}
  {ρ η : ℝ} {W U : Finset (Fin n)}

/-- The three parts of the clause order in Section 7. -/
@[expose] def clauseKey (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (j : Fin m) :
    List (Fin n) ×ₗ List Bool ×ₗ Bool :=
  let V := (F j).vars.sort
  toLex (V, toLex (V.map fun v ↦ decide (x v = (F j).sign v), decide (j ∈ I)))

/-- Use the original index only to distinguish identical occurrences. -/
@[expose] def orderKey (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (j : Fin m) :=
  toLex (clauseKey F I x j, j)

/-- The sorted list contains every original occurrence exactly once. -/
@[expose] def orderList (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  (List.finRange m).mergeSort fun i j ↦ decide (orderKey F I x i ≤ orderKey F I x j)

theorem orderList_length (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    (orderList F I x).length = m := by simp [orderList]

theorem orderList_nodup (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    (orderList F I x).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange m)

theorem orderList_idx (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (j : Fin m) : (orderList F I x).idxOf j < (orderList F I x).length :=
  List.idxOf_lt_length_iff.mpr (List.mem_mergeSort.mpr (List.mem_finRange j))

/-- Compute the permutation mapping sorted indices to original indices. -/
@[expose] def reindex (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    Equiv.Perm (Fin m) where
  toFun i := (orderList F I x).get (i.cast (orderList_length F I x).symm)
  invFun j := ⟨_, (orderList_idx F I x j).trans_eq (orderList_length F I x)⟩
  left_inv _ := Fin.ext (List.get_idxOf (orderList_nodup F I x) _)
  right_inv j := List.idxOf_get (orderList_idx F I x j)

/-- The resulting order is nondecreasing, including the tie breaker. -/
theorem reindex_sorted (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    Monotone (orderKey F I x ∘ reindex F I x) := by
  let le (a b : Fin m) := decide (orderKey F I x a ≤ orderKey F I x b)
  have hs := List.pairwise_mergeSort (le := le)
    (fun _ _ _ h₁ h₂ ↦ decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
    (fun a b ↦ by simp [le, le_total]) (List.finRange m)
  intro a b hab
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · let L := (orderList_length F I x).symm
    exact of_decide_eq_true (hs.rel_get_of_lt (show a.cast L < b.cast L from h))

theorem clauseKey_sorted (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    Monotone (clauseKey F I x ∘ reindex F I x) :=
  fun _ _ h ↦ Prod.Lex.monotone_fst _ _ (reindex_sorted F I x h)

/-- Executable preimage of a clause mask under a permutation. -/
@[expose] def reorder (e : Equiv.Perm (Fin m)) (I : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun i ↦ e i ∈ I

theorem reorder_eq (e : Equiv.Perm (Fin m)) (I : Finset (Fin m)) :
    reorder e I = I.preimage e e.injective.injOn := by
  ext
  simp [reorder]

theorem satisfies_reindex (e : Equiv.Perm (Fin m)) :
    Satisfies (F ∘ e) (I.preimage e e.injective.injOn) x ↔ Satisfies F I x := by
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    exact h i (mem_preimage.mpr hj)
  · exact fun h i hi ↦ h _ (mem_preimage.mp hi)

theorem path_reindex (e : Equiv.Perm (Fin m)) {w : List (Fin n)}
    (h : SatisfyingPath (F ∘ e) (I.preimage e e.injective.injOn) x t w) :
    SatisfyingPath F I x t w := by
  induction h with
  | nil hx => exact .nil ((satisfies_reindex e).mp hx)
  | cons i hx _ ih => exact .cons i ((satisfies_reindex e).mp hx) ih

/-- A returned repair for sorted indices certifies the same output for the
original occurrence indices, including all subformulas in the path test. -/
theorem isRepair_reindex (e : Equiv.Perm (Fin m))
    (h : IsRepair (F ∘ e) (I.preimage e e.injective.injOn) x W U t) :
    IsRepair F I x W U t := by
  refine ⟨(satisfies_reindex e).mp h.initial, h.contains,
    (satisfies_reindex e).mp ?_, h.agrees, ?_⟩
  · rw [preimage_univ]
    exact h.target
  · intro J z hz hu
    obtain ⟨w, hw, hl⟩ := h.paths _ z ((satisfies_reindex e).mpr hz) hu
    exact ⟨w, path_reindex e hw, hl⟩


/-- Two copies of a key cannot have a different key in between. -/
theorem reindex_consecutive (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    {a b c : Fin m} (hab : a ≤ b) (hbc : b ≤ c)
    (hac : clauseKey F I x (reindex F I x a) = clauseKey F I x (reindex F I x c)) :
    clauseKey F I x (reindex F I x a) = clauseKey F I x (reindex F I x b) :=
  (clauseKey_sorted F I x hab).antisymm ((clauseKey_sorted F I x hbc).trans_eq hac.symm)

/-- With the reordered mask, the new formula is already in canonical order. -/
theorem reordered_sorted (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    Monotone (clauseKey (F ∘ reindex F I x) (reorder (reindex F I x) I) x) := by
  intro a b hab
  simpa [clauseKey, reorder] using clauseKey_sorted F I x hab

theorem formulaRegular_reindex (e : Equiv.Perm (Fin m)) (h : FormulaRegular F k D ρ η) :
    FormulaRegular (F ∘ e) k D ρ η :=
  Spread.formulaRegular_subformula e.toEmbedding (fun _ ↦ rfl) h

private theorem card_reindexed (e : Equiv.Perm (Fin m)) {A B : Finset (Fin m)}
    (h : ∀ j, j ∈ A ↔ e j ∈ B) : A.card = B.card := by
  refine card_bij' (fun i _ ↦ e i) (fun i _ ↦ e.symm i) (fun i hi ↦ (h i).mp hi)
    (fun i hi ↦ (h _).mpr ?_) (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.apply_symm_apply _)
  simpa using hi

theorem exceptional_reindex (e : Equiv.Perm (Fin m)) :
    (exceptional (F ∘ e) (I.preimage e e.injective.injOn) x).card =
      (exceptional F I x).card := by
  apply card_reindexed e
  simp [exceptional]

/-- Permute clause vertices and the assigned job while leaving the tree's
variables, root and depths unchanged. -/
noncomputable def Piece.reindex (p : Piece F I x) (e : Equiv.Perm (Fin m)) :
    Piece (F ∘ e) (I.preimage e e.injective.injOn) x where
  tree := {
    vars := p.tree.vars
    clauses := p.tree.clauses.preimage e e.injective.injOn
    root := p.tree.root
    parent := p.tree.parent ∘ e
    child := p.tree.child ∘ e
    level := p.tree.level
    root_mem := p.tree.root_mem
    level_root := p.tree.level_root
    clauses_sub := fun _ hj ↦ mem_preimage.mpr (p.tree.clauses_sub (mem_preimage.mp hj))
    parent_mem := fun _ hj ↦ p.tree.parent_mem _ (mem_preimage.mp hj)
    child_mem := fun _ hj ↦ p.tree.child_mem _ (mem_preimage.mp hj)
    forces := fun _ hj ↦ p.tree.forces _ (mem_preimage.mp hj)
    incident := fun _ hj ↦ p.tree.incident _ (mem_preimage.mp hj)
    level_child := fun _ hj ↦ p.tree.level_child _ (mem_preimage.mp hj)
    incoming := by
      intro v hv hn
      obtain ⟨a, ⟨ha, hc⟩, hu⟩ := p.tree.incoming v hv hn
      refine ⟨e.symm a, ⟨by simpa using ha, by simpa using hc⟩, ?_⟩
      intro b hb
      apply e.injective
      rw [e.apply_symm_apply]
      exact hu _ ⟨mem_preimage.mp hb.1, hb.2⟩ }
  job := e.symm p.job
  complete := by
    intro v hv j hj hf
    change j ∈ p.tree.clauses.preimage e e.injective.injOn
    rw [mem_preimage]
    exact p.complete v hv _ (mem_preimage.mp hj) hf
  incident := by simpa using p.incident
  false_root := by simpa using p.false_root
  outside := by simpa using p.outside

private theorem noTree_reindex (e : Equiv.Perm (Fin m)) (B : Finset (Fin n)) :
    (noTree (F ∘ e) (I.preimage e e.injective.injOn) x k B).card ≤
      (noTree F I x k B).card := by
  classical
  refine card_le_card_of_injOn e (fun i hi ↦ ?_) e.injective.injOn
  obtain ⟨h, hsat, hn⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨?_, hsat, ?_⟩
  · simpa [forcing, multi] using h
  · rintro ⟨p, hj, hs, hd⟩
    exact hn ⟨p.reindex e, by simp [Piece.reindex, hj], hs, hd⟩

/-- None of the three small-set estimates depends on occurrence labels. -/
theorem SmallSets.reindex (h : SmallSets F I x k ρ) (e : Equiv.Perm (Fin m)) :
    SmallSets (F ∘ e) (I.preimage e e.injective.injOn) x k ρ := by
  constructor
  · intro B hB
    exact lt_of_le_of_lt (Nat.cast_le.mpr (noTree_reindex e B)) (h.blocked B hB)
  · intro B hl hu
    refine le_trans (le_of_eq (congrArg Nat.cast ?_)) (h.force B hl hu)
    apply card_reindexed e
    simp [forcedIn, forcing]
  · intro B hl hu
    have hf : (links (F ∘ e) x (forcing (F ∘ e) (I.preimage e e.injective.injOn) x) B).card =
        (links F x (forcing F I x) B).card := by
      apply card_reindexed e
      simp [links, forcing]
    have hm : (links (F ∘ e) x (multi (F ∘ e) x) B).card = (links F x (multi F x) B).card := by
      apply card_reindexed e
      simp [links, multi]
    rw [hf, hm]
    exact h.link B hl hu

end

end Papers.arxiv_2611_05981.LocalRepair
