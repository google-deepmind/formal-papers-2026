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

public import Papers.arxiv_2611_05981.LooseScript

/-!
# Prepending an entire branch preserves the flip order
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {w a b : List (Fin n)}

theorem order_missing (h : p ∉ a ∨ u ∉ a) :
    a.Pairwise fun i j ↦ i = p → j ≠ u := by
  have ht : a.Pairwise fun _ _ ↦ True := List.pairwise_of_forall fun _ _ ↦ trivial
  refine ht.imp_of_mem ?_
  rintro _ _ hi hj _ rfl rfl
  exact h.elim (fun hp ↦ hp hi) (fun hu ↦ hu hj)

theorem Edge.left {C : Clause n} (e : Edge C x a p u) (hd : Disjoint a.toFinset b.toFinset) :
    Edge C x (a ++ b) p u := by
  have hu : u ∉ b := fun h ↦ disjoint_left.mp hd (List.mem_toFinset.mpr e.child)
    (List.mem_toFinset.mpr h)
  refine ⟨List.mem_append_left _ e.parent, List.mem_append_left _ e.child, e.ne, e.forces,
    e.incident, List.pairwise_append.mpr ⟨e.order, order_missing (.inr hu), ?_⟩⟩
  rintro _ _ _ hj _ rfl
  exact hu hj

theorem Edge.right {C : Clause n} (e : Edge C x b p u) (hd : Disjoint a.toFinset b.toFinset) :
    Edge C x (a ++ b) p u := by
  have hp : p ∉ a := fun h ↦ disjoint_right.mp hd (List.mem_toFinset.mpr e.parent)
    (List.mem_toFinset.mpr h)
  refine ⟨List.mem_append_right _ e.parent, List.mem_append_right _ e.child, e.ne, e.forces,
    e.incident, List.pairwise_append.mpr ⟨order_missing (.inl hp), e.order, ?_⟩⟩
  rintro _ hi _ _ rfl
  exact (hp hi).elim

theorem cross_edge (hd : Disjoint a.toFinset b.toFinset)
    (hu : u ∈ a) (hp : p ∈ b) (hf : Forces (F c) x p) (hi : u ∈ (F c).vars) :
    Edge (F c) x (a ++ b) p u := by
  have hu' : u ∉ b := fun h ↦ disjoint_left.mp hd (List.mem_toFinset.mpr hu)
    (List.mem_toFinset.mpr h)
  have hp' : p ∉ a := fun h ↦ disjoint_right.mp hd (List.mem_toFinset.mpr hp)
    (List.mem_toFinset.mpr h)
  refine ⟨List.mem_append_right _ hp, List.mem_append_left _ hu,
    fun e ↦ hp' (e ▸ hu), hf, hi, List.pairwise_append.mpr
      ⟨order_missing (.inl hp'), order_missing (.inr hu'), ?_⟩⟩
  rintro _ hi _ _ rfl
  exact (hp' hi).elim

theorem Script.disjoint (s : Script F x a I) (t : Script F x b J)
    (hd : Disjoint a.toFinset b.toFinset) : Disjoint I J := by
  refine disjoint_left.mpr fun i hi hj ↦ ?_
  obtain ⟨p, hp, hf⟩ := mem_forcing.mp (s.forced hi)
  obtain ⟨q, hq, hg⟩ := mem_forcing.mp (t.forced hj)
  have he : p = q := singleton_injective (hf.symm.trans hg)
  exact disjoint_left.mp hd hp (he.symm ▸ hq)

theorem Script.join (s : Script F x a I) (t : Script F x b J)
    (hd : Disjoint a.toFinset b.toFinset) (hc : c ∉ J) (hu : u ∈ a) (hp : p ∈ b)
    (hf : Forces (F c) x p) (hi : u ∈ (F c).vars) :
    Script F x (a ++ b) (insert c (I ∪ J)) := by
  have hn : c ∉ I := by
    intro h
    obtain ⟨v, hv, he⟩ := mem_forcing.mp (s.forced h)
    have he' : v = p := singleton_injective (he.symm.trans hf)
    exact disjoint_left.mp hd hv (he'.symm ▸ List.mem_toFinset.mpr hp)
  constructor
  · refine List.nodup_append.mpr ⟨s.nodup, t.nodup, ?_⟩
    rintro u ha _ hb rfl
    exact disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  · rw [List.toFinset_append, card_union_of_disjoint hd, card_insert_of_notMem
      (show c ∉ I ∪ J by simp [hn, hc]), card_union_of_disjoint (s.disjoint t hd),
      ← s.size, ← t.size]
    omega
  · intro i h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨p, u, cross_edge hd hu hp hf hi⟩
    rcases mem_union.mp h with ht | ht
    · obtain ⟨p, u, he⟩ := s.edge i ht
      exact ⟨p, u, he.left hd⟩
    · obtain ⟨p, u, he⟩ := t.edge i ht
      exact ⟨p, u, he.right hd⟩

end

end

end Papers.arxiv_2611_05981.Looseness
