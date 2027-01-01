/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "Sharp Bounds for the Reduced
   Sigma Index of Trees", arXiv:2612.31391 (v1), https://arxiv.org/abs/2612.31391.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_31391.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Rooted trees (proof infrastructure, not a result of the paper)

For a tree `T` and a root `ρ`, `par T ρ w` is the neighbour of `w ≠ ρ` that is one step closer
to `ρ` (and `par T ρ ρ = ρ`). Every edge of `T` is `s(w, par T ρ w)` for exactly one `w ≠ ρ`
(`adj_iff_par`, `sum_edges_eq_sum_par`); this follows from counting edges with
`SimpleGraph.IsTree.card_edgeFinset`. The vertex `top T ρ w` is the neighbour of `ρ` on the
path from `w` to `ρ`; it labels the branch of `T - ρ` that contains `w`.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

variable {V : Type*} (T : SimpleGraph V) (ρ : V)

/-- The parent of `w` in the tree `T` rooted at `ρ`: a neighbour of `w` closer to `ρ`
(the root is its own parent). -/
noncomputable def par (w : V) : V := by
  classical
  exact if h : ∃ p, T.Adj w p ∧ T.dist ρ p + 1 = T.dist ρ w then h.choose else ρ

/-- The neighbour of the root on the path from `w` to the root. -/
@[expose] noncomputable def top (w : V) : V := (par T ρ)^[T.dist ρ w - 1] w

theorem top_def (w : V) : top T ρ w = (par T ρ)^[T.dist ρ w - 1] w := rfl

variable {T}

theorem exists_par (hT : T.IsTree) {w : V} (hw : w ≠ ρ) :
    ∃ p, T.Adj w p ∧ T.dist ρ p + 1 = T.dist ρ w := by
  obtain ⟨q, -, hq⟩ := hT.connected.exists_path_of_dist ρ w
  have hnil : ¬ q.reverse.Nil := by
    rw [Walk.nil_reverse]
    exact Walk.not_nil_of_ne hw.symm
  refine ⟨q.reverse.snd, q.reverse.adj_snd hnil, ?_⟩
  have h1 := q.reverse.length_tail_add_one hnil
  have h2 : T.dist q.reverse.snd ρ ≤ q.reverse.tail.length := dist_le _
  rw [Walk.length_reverse] at h1
  rw [dist_comm] at h2
  rcases hT.dist_eq_dist_add_one_of_adj ρ (q.reverse.adj_snd hnil) with h | h <;> omega

theorem par_spec (hT : T.IsTree) {w : V} (hw : w ≠ ρ) :
    T.Adj w (par T ρ w) ∧ T.dist ρ (par T ρ w) + 1 = T.dist ρ w := by
  have h := exists_par ρ hT hw
  unfold par
  split_ifs
  exact h.choose_spec

theorem adj_par (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : T.Adj w (par T ρ w) :=
  (par_spec ρ hT hw).1

theorem dist_par (hT : T.IsTree) {w : V} (hw : w ≠ ρ) :
    T.dist ρ (par T ρ w) + 1 = T.dist ρ w :=
  (par_spec ρ hT hw).2

theorem par_root : par T ρ ρ = ρ := by
  unfold par
  split_ifs with h
  · obtain ⟨p, -, hp⟩ := h
    rw [dist_self] at hp
    omega
  · rfl

theorem dist_eq_zero_iff (hT : T.IsTree) {w : V} : T.dist ρ w = 0 ↔ w = ρ := by
  rw [dist_eq_zero_iff_eq_or_not_reachable]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact absurd (hT.connected ρ w) h
  · intro h
    exact Or.inl h.symm

theorem dist_pos (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : 0 < T.dist ρ w := by
  have := dist_par ρ hT hw
  omega

theorem ne_root_of_dist_pos {w : V} (h : 0 < T.dist ρ w) : w ≠ ρ := by
  rintro rfl
  rw [dist_self] at h
  omega

theorem par_eq_root_iff (hT : T.IsTree) {w : V} (hw : w ≠ ρ) :
    par T ρ w = ρ ↔ T.dist ρ w = 1 := by
  have h := dist_par ρ hT hw
  rw [← dist_eq_zero_iff ρ hT]
  omega

theorem dist_lt_card [Fintype V] (hT : T.IsTree) (w : V) : T.dist ρ w < Fintype.card V := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist ρ w
  rw [← hlen]
  exact hq.length_lt

theorem injOn_parEdge [Fintype V] (hT : T.IsTree) [DecidableEq V] :
    Set.InjOn (fun w => s(w, par T ρ w)) ↑(univ.erase ρ) := by
  intro a ha b hb hab
  have ha' := (mem_erase.mp (mem_coe.mp ha)).1
  have hb' := (mem_erase.mp (mem_coe.mp hb)).1
  rcases Sym2.eq_iff.mp hab with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · have h3 := dist_par ρ hT ha'
    have h4 := dist_par ρ hT hb'
    rw [h2] at h3
    rw [← h1] at h4
    omega

theorem image_parEdge [Fintype V] (hT : T.IsTree) [DecidableEq V] [DecidableRel T.Adj] :
    (univ.erase ρ).image (fun w => s(w, par T ρ w)) = T.edgeFinset := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    rw [mem_edgeFinset, mem_edgeSet]
    exact adj_par ρ hT (mem_erase.mp hw).1
  · rw [card_image_of_injOn (injOn_parEdge ρ hT), card_erase_of_mem (mem_univ _), card_univ]
    have := hT.card_edgeFinset
    omega

/-- Every edge of a rooted tree joins a non-root vertex to its parent. -/
theorem adj_iff_par [Finite V] (hT : T.IsTree) {a b : V} :
    T.Adj a b ↔ (a ≠ ρ ∧ b = par T ρ a) ∨ (b ≠ ρ ∧ a = par T ρ b) := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro h
    have he : s(a, b) ∈ T.edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact h
    rw [← image_parEdge ρ hT, mem_image] at he
    obtain ⟨w, hw, hwe⟩ := he
    have hw' := (mem_erase.mp hw).1
    rcases Sym2.eq_iff.mp hwe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hw', rfl⟩
    · exact Or.inr ⟨hw', rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · exact adj_par ρ hT ha
    · exact (adj_par ρ hT hb).symm

/-- A sum over the edges of a rooted tree is a sum over the non-root vertices. -/
theorem sum_edges_eq_sum_par [Fintype V] (hT : T.IsTree) [DecidableEq V] [DecidableRel T.Adj]
    {M : Type*} [AddCommMonoid M] (F : Sym2 V → M) :
    ∑ e ∈ T.edgeFinset, F e = ∑ w ∈ univ.erase ρ, F s(w, par T ρ w) := by
  rw [← image_parEdge ρ hT, sum_image (injOn_parEdge ρ hT)]

section degree

variable [Fintype V] [DecidableEq V] [DecidableRel T.Adj]

theorem neighborFinset_eq_of_ne (hT : T.IsTree) {w : V} (hw : w ≠ ρ) :
    T.neighborFinset w = insert (par T ρ w) ({x | x ≠ ρ ∧ par T ρ x = w} : Finset V) := by
  refine Finset.ext fun x => ?_
  rw [mem_neighborFinset, adj_iff_par ρ hT, mem_insert, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro (⟨-, rfl⟩ | ⟨hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, rfl⟩
  · rintro (rfl | ⟨hx, rfl⟩)
    · exact Or.inl ⟨hw, rfl⟩
    · exact Or.inr ⟨hx, rfl⟩

theorem neighborFinset_root (hT : T.IsTree) :
    T.neighborFinset ρ = ({x | x ≠ ρ ∧ par T ρ x = ρ} : Finset V) := by
  refine Finset.ext fun x => ?_
  rw [mem_neighborFinset, adj_iff_par ρ hT, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro (⟨h, -⟩ | ⟨hx, h⟩)
    · exact absurd rfl h
    · exact ⟨hx, h.symm⟩
  · rintro ⟨hx, h⟩
    exact Or.inr ⟨hx, h.symm⟩

/-- The degree of a non-root vertex is its number of children plus one. -/
theorem degree_eq_of_ne (hT : T.IsTree) {w : V} (hw : w ≠ ρ) :
    T.degree w = #{x | x ≠ ρ ∧ par T ρ x = w} + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_of_ne ρ hT hw, card_insert_of_notMem]
  rw [mem_filter]
  rintro ⟨-, hp, hpp⟩
  have h1 := dist_par ρ hT hw
  have h2 := dist_par ρ hT hp
  rw [hpp] at h2
  omega

/-- The degree of the root is its number of children. -/
theorem degree_root (hT : T.IsTree) : T.degree ρ = #{x | x ≠ ρ ∧ par T ρ x = ρ} := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_root ρ hT]

omit [DecidableEq V] in
theorem one_le_degree_of_ne (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : 1 ≤ T.degree w := by
  classical
  rw [degree_eq_of_ne ρ hT hw]
  omega

omit [DecidableEq V] in
/-- A non-root vertex with a child has degree at least two. -/
theorem two_le_degree_par (hT : T.IsTree) {x : V} (hx : x ≠ ρ) (hp : par T ρ x ≠ ρ) :
    2 ≤ T.degree (par T ρ x) := by
  classical
  rw [degree_eq_of_ne ρ hT hp]
  have : 0 < #{y | y ≠ ρ ∧ par T ρ y = par T ρ x} :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx, rfl⟩⟩
  omega

omit [DecidableEq V] in
/-- In a tree with at least two vertices every vertex has degree at least one. -/
theorem one_le_degree (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v := by
  classical
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hn v
  exact one_le_degree_of_ne w hT hw.symm

end degree

theorem dist_iterate_par (hT : T.IsTree) (w : V) :
    ∀ t ≤ T.dist ρ w, T.dist ρ ((par T ρ)^[t] w) + t = T.dist ρ w
  | 0, _ => rfl
  | t + 1, ht => by
    have h := dist_iterate_par hT w t (by omega)
    have hne : (par T ρ)^[t] w ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
    rw [Function.iterate_succ_apply']
    have := dist_par ρ hT hne
    omega

theorem dist_top (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : T.dist ρ (top T ρ w) = 1 := by
  have h := dist_iterate_par ρ hT w (T.dist ρ w - 1) (by omega)
  have := dist_pos ρ hT hw
  rw [top_def]
  omega

theorem adj_top (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : T.Adj ρ (top T ρ w) :=
  dist_eq_one_iff_adj.mp (dist_top ρ hT hw)

theorem top_ne_root (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : top T ρ w ≠ ρ :=
  ne_root_of_dist_pos (T := T) ρ (by rw [dist_top ρ hT hw]; omega)

theorem par_top (hT : T.IsTree) {w : V} (hw : w ≠ ρ) : par T ρ (top T ρ w) = ρ :=
  (par_eq_root_iff ρ hT (top_ne_root ρ hT hw)).mpr (dist_top ρ hT hw)

theorem top_of_dist_eq_one {w : V} (h : T.dist ρ w = 1) : top T ρ w = w := by
  unfold top
  rw [h]
  rfl

theorem top_par (hT : T.IsTree) {w : V} (hw : w ≠ ρ) (hp : par T ρ w ≠ ρ) :
    top T ρ (par T ρ w) = top T ρ w := by
  have h1 := dist_par ρ hT hw
  have h2 := dist_pos ρ hT hp
  obtain ⟨d, hd⟩ : ∃ d, T.dist ρ (par T ρ w) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
  have h3 : T.dist ρ w - 1 = d + 1 := by omega
  unfold top
  rw [hd, h3, Nat.add_sub_cancel, Function.iterate_succ_apply]

theorem iterate_par_ne_root (hT : T.IsTree) {w : V} {t : ℕ} (ht : t < T.dist ρ w) :
    (par T ρ)^[t] w ≠ ρ := by
  have := dist_iterate_par ρ hT w t ht.le
  exact ne_root_of_dist_pos (T := T) ρ (by omega)

theorem top_iterate (hT : T.IsTree) (w : V) :
    ∀ t, t < T.dist ρ w → top T ρ ((par T ρ)^[t] w) = top T ρ w
  | 0, _ => rfl
  | t + 1, ht => by
    rw [Function.iterate_succ_apply', top_par ρ hT (iterate_par_ne_root ρ hT (by omega)),
      top_iterate hT w t (by omega)]
    rw [← Function.iterate_succ_apply' (par T ρ)]
    exact iterate_par_ne_root ρ hT ht

/-- If no non-root vertex has two children, then a non-root vertex is determined by its branch
and its distance from the root. -/
theorem eq_of_top_eq_of_dist_eq (hT : T.IsTree)
    (hc : ∀ x y, x ≠ ρ → y ≠ ρ → par T ρ x ≠ ρ → par T ρ x = par T ρ y → x = y) :
    ∀ d, ∀ w w', T.dist ρ w = d + 1 → T.dist ρ w' = d + 1 → top T ρ w = top T ρ w' → w = w'
  | 0, w, w', h, h', ht => by
    rw [top_of_dist_eq_one ρ h, top_of_dist_eq_one ρ h'] at ht
    exact ht
  | d + 1, w, w', h, h', ht => by
    have hw : w ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
    have hw' : w' ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
    have p1 := dist_par ρ hT hw
    have p2 := dist_par ρ hT hw'
    have hp : par T ρ w ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
    have hp' : par T ρ w' ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
    refine hc w w' hw hw' hp (eq_of_top_eq_of_dist_eq hT hc d _ _ (by omega) (by omega) ?_)
    rw [top_par ρ hT hw hp, top_par ρ hT hw' hp']
    exact ht

/-- A non-root vertex `w` has at least `dist ρ w` vertices in its branch. -/
theorem dist_le_card_branch [Fintype V] (hT : T.IsTree) [DecidableEq V] (w : V) :
    T.dist ρ w ≤ #{x ∈ univ.erase ρ | top T ρ x = top T ρ w} := by
  have h := card_le_card_of_injOn (s := range (T.dist ρ w))
    (t := {x ∈ univ.erase ρ | top T ρ x = top T ρ w}) (fun t => (par T ρ)^[t] w) ?_ ?_
  · rwa [card_range] at h
  · intro t ht
    have ht' := mem_range.mp (mem_coe.mp ht)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨iterate_par_ne_root ρ hT ht', mem_univ _⟩,
      top_iterate ρ hT w t ht'⟩)
  · intro s hs t ht hst
    have h1 := dist_iterate_par ρ hT w s (mem_range.mp (mem_coe.mp hs)).le
    have h2 := dist_iterate_par ρ hT w t (mem_range.mp (mem_coe.mp ht)).le
    have h3 : T.dist ρ ((par T ρ)^[s] w) = T.dist ρ ((par T ρ)^[t] w) := congrArg _ hst
    omega

end Papers.arxiv_2612_31391
