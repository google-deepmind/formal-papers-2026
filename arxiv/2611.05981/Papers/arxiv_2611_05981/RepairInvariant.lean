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

/-!
# Preservation of the repair invariants

Tree addition gives the new tree priority, in reverse depth order. Removing
trees only restricts the order on the surviving representatives.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

variable {s : State F I x} {p : Piece F I x} {j : Fin m}

theorem new_jobs (h : Valid s W k) (hj : s.pending p.job)
    (hd : Disjoint p.tree.vars s.U) : Disjoint p.jobs (s.assigned ∪ s.J) := by
  refine disjoint_left.mpr ?_
  intro l hl ha
  rcases mem_insert.mp hl with rfl | hl
  · exact (mem_union.mp ha).elim hj.2.1 hj.2.2
  have ht : p.tree.parent l ∈ sat (F l) x := by
    rw [show sat (F l) x = {p.tree.parent l} from p.tree.forces l hl]
    exact mem_singleton_self _
  exact disjoint_left.mp hd (p.tree.parent_mem l hl) (h.covered l ha ht)

private theorem new_order (h : Valid s W k) (hj : s.pending p.job)
    (hd : Disjoint p.tree.vars s.U) : Ordered (attach s p) := by
  classical
  obtain ⟨r, hr⟩ := h.order
  let a := p.tree.vars.sup p.tree.level
  have ha (v) (hv : v ∈ p.tree.vars) : p.tree.level v ≤ a := le_sup hv
  refine ⟨fun v ↦ if v ∈ p.tree.vars then a - p.tree.level v else a + 1 + r v, ?_⟩
  intro q hq l hl v hv ht
  dsimp only
  rw [attach_trees] at ht
  rcases mem_insert.mp hq with hq | hq
  · subst q
    rw [ite_eq_left (p.rep_mem hl)]
    rcases mem_insert.mp hl with rfl | hl
    · rw [ite_eq_right (disjoint_right.mp hd (hj.1 hv))]
      omega
    · rw [show sat (F l) x = {p.tree.parent l} from p.tree.forces l hl] at hv
      obtain rfl := mem_singleton.mp hv
      rw [ite_eq_left (p.tree.parent_mem l hl), p.rep_child hl, p.tree.level_child l hl]
      have he := ha _ (p.tree.child_mem l hl)
      rw [p.tree.level_child l hl] at he
      omega
  · have htq : q.rep l ∈ s.trees := mem_biUnion.mpr ⟨q, hq, q.rep_mem hl⟩
    have htv := h.covered l (mem_union_left _ (mem_biUnion.mpr ⟨q, hq, hl⟩)) hv
    have hv' := disjoint_right.mp hd htv
    rw [ite_eq_right (disjoint_right.mp hd (h.trees htq)), ite_eq_right hv']
    exact Nat.add_lt_add_left (hr q hq l hl v hv ((mem_union.mp ht).resolve_left hv')) _

private theorem disjoint_extend {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → Finset B) {S : Finset A} {a : A}
    (hd : Disjoint (f a) (S.biUnion f))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j)) :
    ∀ i ∈ insert a S, ∀ j ∈ insert a S, i ≠ j → Disjoint (f i) (f j) := by
  intro i hi j hj hne
  rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
  · contradiction
  · exact hd.mono_right (subset_biUnion_of_mem f hj')
  · exact (hd.mono_right (subset_biUnion_of_mem f hi')).symm
  · exact hs _ hi' _ hj' hne

/-- Adding a fresh complete tree preserves the invariants. -/
theorem Valid.attach (h : Valid s W k) (hj : s.pending j) (hf : Fits s k j p) :
    Valid (LocalRepair.attach s p) W k := by
  classical
  obtain ⟨rfl, hs, hd⟩ := hf
  have hnew := new_jobs h hj hd
  refine ⟨h.start.trans subset_union_left, ?_, h.matched.trans subset_union_left,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, new_order h hj hd⟩
  · rw [attach_trees]
    exact union_subset subset_union_right (h.trees.trans subset_union_left)
  · rw [attach_trees]
    exact disjoint_union_left.mpr ⟨hd.mono_right h.start, h.avoid⟩
  · rw [attach_trees]
    exact disjoint_union_left.mpr ⟨hd.mono_right h.matched, h.separate⟩
  · rw [attach_jobs]
    exact disjoint_union_left.mpr ⟨hnew.mono_right subset_union_right, h.clauses⟩
  · exact disjoint_extend (fun q : Piece F I x ↦ q.tree.vars) (hd.mono_right h.trees)
      h.disjoint_vars
  · exact disjoint_extend Piece.jobs (hnew.mono_right subset_union_left) h.disjoint_jobs
  · rw [attach_jobs, union_assoc]
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · rcases mem_insert.mp hl with rfl | hl
      · exact hj.1.trans subset_union_left
      · rw [show sat (F l) x = {p.tree.parent l} from p.tree.forces l hl]
        exact singleton_subset_iff.mpr (mem_union_right _ (p.tree.parent_mem l hl))
    · exact (h.covered l hl).trans subset_union_left
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hs
    · exact h.small _ hq

/-- Restricting the surviving forest after augmentation preserves the invariants. -/
theorem Valid.rematch (h : Valid s W k) (hj : s.pending j)
    (N : PairMatching F (insert j s.J)) : Valid (LocalRepair.rematch s j N) W k := by
  let t := LocalRepair.rematch s j N
  have hsub : t.forest ⊆ s.forest := filter_subset _ _
  have ht : t.trees ⊆ s.trees := fun _ hv ↦ by
    obtain ⟨q, hq, hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨q, hsub hq, hv⟩
  have ha : t.assigned ⊆ s.assigned := fun _ hv ↦ by
    obtain ⟨q, hq, hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨q, hsub hq, hv⟩
  refine ⟨h.start.trans subset_union_left, ht.trans (h.trees.trans subset_union_left),
    subset_union_right, h.avoid.mono_left ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro v hv hm
    obtain ⟨q, hq, hv⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (mem_filter.mp hq).2 hv hm
  · refine disjoint_left.mpr ?_
    intro i hi hm
    rcases mem_insert.mp hm with rfl | hm'
    · exact hj.2.1 (ha hi)
    · exact disjoint_left.mp h.clauses (ha hi) hm'
  · exact fun a ha b hb ↦ h.disjoint_vars a (hsub ha) b (hsub hb)
  · exact fun a ha b hb ↦ h.disjoint_jobs a (hsub ha) b (hsub hb)
  · intro l hl
    suffices sat (F l) x ⊆ s.U from this.trans subset_union_left
    rcases mem_union.mp hl with hl' | hl'
    · exact h.covered l (mem_union_left _ (ha hl'))
    rcases mem_insert.mp hl' with rfl | hl''
    · exact hj.1
    · exact h.covered l (mem_union_right _ hl'')
  · exact fun a ha ↦ h.small a (hsub ha)
  · obtain ⟨r, hr⟩ := h.order
    exact ⟨r, fun q hq l hl v hv hv' ↦ hr q (hsub hq) l hl v hv (ht hv')⟩

end

end

end Papers.arxiv_2611_05981.LocalRepair
