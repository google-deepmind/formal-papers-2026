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

public import Papers.arxiv_2611_05981.LooseSpine

/-!
# All outstanding clauses force the subtree of obstructed attachments
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {w a b : List (Fin n)}

/-- The subtree T tracks the original root and the singleton additions.
At least t selected clauses force variables of T after t attachments. -/
structure Border (k : ℕ) (v : Fin n) (t : ℕ) (w : List (Fin n)) (I : Finset (Fin m))
    (T : ForcingTree F univ x) : Prop where
  root : T.root = v
  vars : T.vars ⊆ w.toFinset
  clauses : T.clauses ⊆ I
  blocked : ∀ i ∈ T.clauses, obstructed k F x (F i)
  cover : ∀ i ∉ I, ∀ u ∈ w.toFinset, Forces (F i) x u → u ∈ T.vars
  count : t ≤ (I ∩ forcing F x T.vars).card

theorem Border.start (k : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n) :
    Border k v 0 [v] ∅ (seed F x v) := by
  constructor <;> simp [seed]

theorem Border.count_step (h : Border k v t w I T) (hc : c ∉ I)
    (hp : p ∈ w.toFinset) (hf : Forces (F c) x p) (hs : T.vars ⊆ U)
    (hi : I ⊆ J) (hj : c ∈ J) :
    t + 1 ≤ (J ∩ forcing F x U).card := by
  have he : insert c (I ∩ forcing F x T.vars) ⊆ J ∩ forcing F x U := by
    exact insert_subset (mem_inter.mpr ⟨hj, mem_forcing.mpr
      ⟨p, hs (h.cover c hc p hp hf), hf⟩⟩) (inter_subset_inter hi (forcing_mono hs))
  have ht := card_le_card he
  rw [card_insert_of_notMem (fun hh ↦ hc (mem_inter.mp hh).1)] at ht
  exact (Nat.add_le_add_right h.count 1).trans ht

theorem Border.full (h : Border k v t w I T) (hc : c ∉ I)
    (hp : p ∈ w.toFinset) (hf : Forces (F c) x p)
    (hr : forcing F x a.toFinset ⊆ J) :
    Border k v (t + 1) (a ++ w) (insert c (J ∪ I)) T := by
  have hi : I ⊆ insert c (J ∪ I) := subset_union_right.trans (subset_insert _ _)
  refine ⟨h.root, ?_, h.clauses.trans hi, h.blocked, ?_,
    h.count_step hc hp hf (Subset.refl _) hi (mem_insert_self _ _)⟩
  · rw [List.toFinset_append]
    exact h.vars.trans subset_union_right
  · intro i hn u hu hg
    rw [List.toFinset_append] at hu
    rcases mem_union.mp hu with hu | hu
    · exact (hn (mem_insert_of_mem (mem_union_left _ (hr (mem_forcing.mpr ⟨u, hu, hg⟩))))).elim
    · exact h.cover i (fun h' ↦ hn (hi h')) u hu hg

theorem Border.leaf (h : Border k v t w I T) (hc : c ∉ I)
    (hp : p ∈ w.toFinset) (hf : Forces (F c) x p)
    (hu : u ∈ (F c).vars) (hn : u ∉ w.toFinset) (ho : obstructed k F x (F c)) :
    ∃ R : ForcingTree F univ x, Border k v (t + 1) (u :: w) (insert c I) R := by
  obtain ⟨R, hr, hv, hj⟩ := add_leaf T (h.cover c hc p hp hf)
    (fun he ↦ hc (h.clauses he)) hf hu (fun he ↦ hn (h.vars he))
  refine ⟨R, hr.trans h.root, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv, List.toFinset_cons]
    exact insert_subset_insert _ h.vars
  · rw [hj]
    exact insert_subset_insert _ h.clauses
  · rw [hj]
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ho
    · exact h.blocked i hi
  · rw [hv, List.toFinset_cons]
    intro i hi y hy hg
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (h.cover i (fun h' ↦ hi (mem_insert_of_mem h')) y hy hg)
  · rw [hv]
    exact h.count_step hc hp hf (subset_insert _ _) (subset_insert _ _) (mem_insert_self _ _)

theorem Border.bad (h : Border k v t w I T) (hc : c ∉ I)
    (hp : p ∈ w.toFinset) (hf : Forces (F c) x p) : bad k (t + 1) v F x := by
  have he := h.count_step hc hp hf (Subset.refl _) (subset_univ I) (mem_univ _)
  rw [univ_inter] at he
  exact ⟨T, h.root, h.blocked, he⟩

end

end

end Papers.arxiv_2611_05981.Looseness
