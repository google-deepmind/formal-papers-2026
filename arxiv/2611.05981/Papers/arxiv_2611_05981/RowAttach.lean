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

public import Papers.arxiv_2611_05981.RowAttachBase

/-!
# Joining disjoint complete trees under one forcing row

The forward expansion gives an ordered list of clauses and a tree
under each clause. Recover the indices of the clauses in the original
multiset, respecting multiplicities, and glue the trees at the new root.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m j r : ℕ} {z : Assignment n} {v : Fin n} {S : Multiset (RandomClause n k)}

variable {F : Formula n m}

/-- Match the ordered row to its occurrences in the indexed formula. -/
private theorem row_embedding
    (d : Fin j → {c : RandomClause n k // Forces (drawClause c) z v})
    (hr : S.filter (fun c ↦ Forces (drawClause c) z v) = bag (fun i ↦ (d i).val)) :
    ∃ e : Fin j ↪ Fin S.toList.length, (∀ i, indexed S (e i) = (d i).val) ∧
      ∀ t, Forces (drawFormula (indexed S) t) z v → ∃ i, e i = t := by
  let P := fun c : RandomClause n k ↦ Forces (drawClause c) z v
  obtain ⟨e, he⟩ := embedding_of_bag_le (hr.ge.trans
    ((Multiset.filter_le P S).trans (bag_indexed S).ge))
  refine ⟨e, fun i ↦ (he i).symm, ?_⟩
  have eq : univ.map e = univ.filter fun t ↦ P (indexed S t) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i, _, rfl⟩ := mem_map.mp ht
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← he]
      exact (d i).property
    · rw [card_map, card_fin, ← countP_bag P (indexed S), bag_indexed,
        Multiset.countP_eq_card_filter, show S.filter P = _ from hr]
      have h := countP_bag (fun _ ↦ True) (fun i ↦ (d i).val)
      simpa using h.le
  intro t ht
  have hm : t ∈ univ.map e := eq.symm ▸ mem_filter.mpr ⟨mem_univ _, ht⟩
  obtain ⟨i, _, hi⟩ := mem_map.mp hm
  exact ⟨i, hi⟩

namespace RowJoin

variable {T : Fin j → ForcingTree F univ z} {e : Fin j ↪ Fin m}

private theorem branch_eq (hd : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars)
    {i l : Fin j} {u : Fin n} (hi : u ∈ (T i).vars) (hl : u ∈ (T l).vars) : i = l :=
  by_contra fun h ↦ disjoint_left.mp (hd h) hi hl

private theorem no_conn (hv : ∀ i, v ∉ (T i).vars)
    (hp : ∀ i, Forces (F (e i)) z v) (i l : Fin j) : e i ∉ (T l).clauses := by
  intro h
  have he := singleton_injective ((T l).forces (e i) h |>.symm.trans (hp i))
  exact hv l (he ▸ (T l).parent_mem _ h)

open scoped Classical in
private noncomputable def edge (v : Fin n) (e : Fin j ↪ Fin m)
    (T : Fin j → ForcingTree F univ z) (t : Fin m) : Fin n × Fin n :=
  if h : ∃ i, e i = t then (v, (T h.choose).root)
  else if h : ∃ i, t ∈ (T i).clauses then ((T h.choose).parent t, (T h.choose).child t)
  else (v, v)

private theorem edge_connector (i : Fin j) :
    edge v e T (e i) = (v, (T i).root) := by
  have h : ∃ l, e l = e i := ⟨i, rfl⟩
  rw [edge, dite_eq_left h, e.injective h.choose_spec]

private theorem edge_branch (hv : ∀ i, v ∉ (T i).vars)
    (hp : ∀ i, Forces (F (e i)) z v)
    (hd : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars)
    {i : Fin j} {t : Fin m} (hi : t ∈ (T i).clauses) :
    edge v e T t = ((T i).parent t, (T i).child t) := by
  have hn : ¬∃ l, e l = t := by
    rintro ⟨l, rfl⟩
    exact no_conn hv hp l i hi
  have h : ∃ l, t ∈ (T l).clauses := ⟨i, hi⟩
  have he := singleton_injective (((T h.choose).forces t h.choose_spec).symm.trans
    ((T i).forces t hi))
  have he' : h.choose = i := branch_eq hd
    (he ▸ (T h.choose).parent_mem t h.choose_spec) ((T i).parent_mem t hi)
  rw [edge, dite_eq_right hn, dite_eq_left h, he']

private def rise (T : Fin j → ForcingTree F univ z) (u : Fin n) :=
  ∑ i, if u ∈ (T i).vars then (T i).level u + 1 else 0

private theorem rise_branch (hd : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars)
    {i : Fin j} {u : Fin n} (hu : u ∈ (T i).vars) : rise T u = (T i).level u + 1 := by
  rw [rise, sum_eq_single i, ite_eq_left hu]
  · intro l _ hli
    exact ite_eq_right fun hl ↦ hli (branch_eq hd hl hu)
  · simp

private theorem rise_root (hv : ∀ i, v ∉ (T i).vars) : rise T v = 0 := by
  simp [rise, hv]

private def vertices (v : Fin n) (T : Fin j → ForcingTree F univ z) :=
  insert v (univ.biUnion fun i ↦ (T i).vars)

private def arcs (e : Fin j ↪ Fin m) (T : Fin j → ForcingTree F univ z) :=
  univ.map e ∪ (univ.biUnion fun i ↦ (T i).clauses)

private theorem mem_vertices {u : Fin n} :
    u ∈ vertices v T ↔ u = v ∨ ∃ i, u ∈ (T i).vars := by
  simp [vertices]

private theorem mem_arcs {t : Fin m} :
    t ∈ arcs e T ↔ (∃ i, e i = t) ∨ ∃ i, t ∈ (T i).clauses := by
  simp [arcs]

private theorem edge_spec (hv : ∀ i, v ∉ (T i).vars)
    (hp : ∀ i, Forces (F (e i)) z v)
    (hu : ∀ i, (T i).root ∈ (F (e i)).vars)
    (hd : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars)
    (t : Fin m) (ht : t ∈ arcs e T) :
    (edge v e T t).1 ∈ vertices v T ∧ (edge v e T t).2 ∈ vertices v T ∧
      Forces (F t) z (edge v e T t).1 ∧ (edge v e T t).2 ∈ (F t).vars ∧
      rise T (edge v e T t).2 = rise T (edge v e T t).1 + 1 := by
  rw [mem_vertices, mem_vertices]
  rcases mem_arcs.mp ht with ⟨i, rfl⟩ | ⟨i, hi⟩
  · rw [edge_connector]
    refine ⟨.inl rfl, .inr ⟨i, (T i).root_mem⟩, hp i, hu i, ?_⟩
    exact (rise_branch hd (T i).root_mem).trans
      (congrArg (· + 1) ((T i).level_root.trans (rise_root hv).symm))
  · rw [edge_branch hv hp hd hi]
    have h₁ := (T i).parent_mem t hi
    have h₂ := (T i).child_mem t hi
    refine ⟨.inr ⟨i, h₁⟩, .inr ⟨i, h₂⟩, (T i).forces t hi, (T i).incident t hi, ?_⟩
    dsimp only
    rw [rise_branch hd h₂, rise_branch hd h₁, (T i).level_child t hi]

/-- Identify the branch of each incoming edge by its child. -/
private theorem edge_into (hv : ∀ i, v ∉ (T i).vars)
    (hp : ∀ i, Forces (F (e i)) z v)
    (hd : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars)
    {u : Fin n} {i : Fin j} (hu : u ∈ (T i).vars) {t : Fin m}
    (h : t ∈ arcs e T ∧ (edge v e T t).2 = u) :
    t = e i ∧ (T i).root = u ∨ t ∈ (T i).clauses ∧ (T i).child t = u := by
  obtain ⟨ht, rfl⟩ := h
  rcases mem_arcs.mp ht with ⟨l, rfl⟩ | ⟨l, hl⟩
  · rw [edge_connector] at hu ⊢
    obtain rfl := branch_eq hd hu (T l).root_mem
    exact .inl ⟨rfl, rfl⟩
  · rw [edge_branch hv hp hd hl] at hu ⊢
    obtain rfl := branch_eq hd hu ((T l).child_mem _ hl)
    exact .inr ⟨hl, rfl⟩

private theorem edge_incoming (hv : ∀ i, v ∉ (T i).vars)
    (hp : ∀ i, Forces (F (e i)) z v)
    (hd : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars)
    (u : Fin n) (hu : u ∈ vertices v T) (hn : u ≠ v) :
    ∃! t, t ∈ arcs e T ∧ (edge v e T t).2 = u := by
  obtain ⟨i, hi⟩ := (mem_vertices.mp hu).resolve_left hn
  by_cases h : u = (T i).root
  · refine ⟨e i, ⟨mem_arcs.mpr (.inl ⟨i, rfl⟩), by rw [edge_connector, h]⟩, ?_⟩
    intro t ht
    rcases edge_into hv hp hd hi ht with ht | ⟨ht, he⟩
    · exact ht.1
    · have hl := (T i).level_child t ht
      rw [he, h, (T i).level_root] at hl
      omega
  obtain ⟨t, ⟨ht, he⟩, huniq⟩ := (T i).incoming u hi h
  refine ⟨t, ⟨mem_arcs.mpr (.inr ⟨i, ht⟩), ?_⟩, ?_⟩
  · rw [edge_branch hv hp hd ht]
    exact he
  · intro l hl
    exact huniq l ((edge_into hv hp hd hi hl).resolve_left fun h' ↦ h h'.2.symm)

end RowJoin

open RowJoin

/-- Join the child trees for all occurrences forcing the parent variable.
The allowed sets must be disjoint and omit the parent. The row itself
may contain repeated clauses. -/
theorem rooted_join (d : Fin j → {c : RandomClause n k // Forces (drawClause c) z v})
    (u : Fin j → Fin n) (W : Fin j → Finset (Fin n)) (b : Fin j → ℕ)
    (hr : S.filter (fun c ↦ Forces (drawClause c) z v) = bag (fun i ↦ (d i).val))
    (hu : ∀ i, u i ∈ (drawClause (d i).val).vars) (hv : ∀ i, v ∉ W i)
    (hd : Pairwise (fun i l ↦ Disjoint (W i) (W l)))
    (ht : ∀ i, Rooted r z (u i) (W i) (b i) S) :
    Rooted (r + 1) z v (insert v (univ.biUnion W)) ((∑ i, b i) + 1) S := by
  classical
  let F := drawFormula (indexed S)
  obtain ⟨e, he, hcov⟩ := row_embedding d hr
  unfold Rooted at ht
  choose T hroot hcomp hsub hsize hdepth using ht
  have hp (i) : Forces (F (e i)) z v := by
    rw [show F (e i) = drawClause (d i).val from congrArg drawClause (he i)]
    exact (d i).property
  have hm (i) : (T i).root ∈ (F (e i)).vars := by
    rw [show F (e i) = drawClause (d i).val from congrArg drawClause (he i), hroot i]
    exact hu i
  have hv' (i) : v ∉ (T i).vars := fun h ↦ hv i (hsub i h)
  have hd' : Pairwise fun i l ↦ Disjoint (T i).vars (T l).vars :=
    fun i l h ↦ (hd h).mono (hsub i) (hsub l)
  have hs := edge_spec hv' hp hm hd'
  let U : ForcingTree F univ z := {
    vars := vertices v T
    clauses := arcs e T
    root := v
    parent := fun t ↦ (edge v e T t).1
    child := fun t ↦ (edge v e T t).2
    level := rise T
    root_mem := mem_insert_self _ _
    level_root := rise_root hv'
    clauses_sub := subset_univ _
    parent_mem := fun t h ↦ (hs t h).1
    child_mem := fun t h ↦ (hs t h).2.1
    forces := fun t h ↦ (hs t h).2.2.1
    incident := fun t h ↦ (hs t h).2.2.2.1
    level_child := fun t h ↦ (hs t h).2.2.2.2
    incoming := edge_incoming hv' hp hd' }
  refine ⟨U, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht hf
    apply mem_arcs.mpr
    rcases mem_vertices.mp hx with rfl | ⟨i, hi⟩
    · exact .inl (hcov t hf)
    · exact .inr ⟨i, hcomp i x hi t ht hf⟩
  · intro x hx
    rcases mem_vertices.mp hx with rfl | ⟨i, hi⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, hsub i hi⟩)
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hsize i)) _)
  · intro x hx
    change rise T x ≤ r + 1
    rcases mem_vertices.mp hx with rfl | ⟨i, hi⟩
    · rw [rise_root hv']
      exact Nat.zero_le _
    · rw [rise_branch hd' hi]
      exact Nat.succ_le_succ (hdepth i x hi)

end

end Papers.arxiv_2611_05981.LocalRepair
