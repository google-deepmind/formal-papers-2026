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
public import Papers.arxiv_2612_31391.Rooted
import Papers.arxiv_2612_31391.Identities
import Papers.arxiv_2612_31391.Structure
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Spiders (proof infrastructure for Theorems 3.2 and 4.3)

* `degree_spiderGraph_some_le`: every vertex of a spider other than the centre has degree at
  most two;
* `nonempty_iso_spiderGraph`: a tree rooted at `ρ` in which every other vertex has degree at most
  two is isomorphic to the spider whose legs are the branches at `ρ` (`legs`);
* `card_two_lt_le_one_iff`: a tree of order at least three has at most one vertex of degree
  greater than two if and only if it is a path or a spider;
* `sigma_eq_of_iso`: the sigma index is invariant under graph isomorphism;
* the order, maximum degree and sigma index of `S_{2,2,2}` (Figure 1), by evaluation.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

/-! ### The spider graph -/

section SpiderGraph

variable {r : ℕ} {k : Fin r → ℕ}

theorem sigma_ext_of_val {x y : Σ i : Fin r, Fin (k i)} (h1 : x.1 = y.1)
    (h2 : x.2.val = y.2.val) : x = y := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain rfl : i = j := h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

theorem spiderGraph_adj_none_some (x : Σ i : Fin r, Fin (k i)) :
    (spiderGraph k).Adj none (some x) ↔ x.2.val = 0 := Iff.rfl

theorem spiderGraph_adj_some_none (x : Σ i : Fin r, Fin (k i)) :
    (spiderGraph k).Adj (some x) none ↔ x.2.val = 0 := Iff.rfl

theorem spiderGraph_adj_some_some (x y : Σ i : Fin r, Fin (k i)) :
    (spiderGraph k).Adj (some x) (some y) ↔
      x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := Iff.rfl

theorem not_spiderGraph_adj_none_none : ¬ (spiderGraph k).Adj none none := fun h => h

/-- Every vertex of a spider other than the centre has degree at most two. -/
theorem degree_spiderGraph_some_le (x : Σ i : Fin r, Fin (k i))
    [Fintype ((spiderGraph k).neighborSet (some x))] :
    (spiderGraph k).degree (some x) ≤ 2 := by
  rw [← card_neighborSet_eq_degree]
  have hs : ∀ y : Σ i : Fin r, Fin (k i),
      (∃ w, some y = some w ∧ x.2.val + 1 = w.2.val) ↔ x.2.val + 1 = y.2.val :=
    fun y => ⟨fun ⟨w, hw, h⟩ => by rw [Option.some_inj.mp hw]; exact h, fun h => ⟨y, rfl, h⟩⟩
  have hinj : Function.Injective fun z : (spiderGraph k).neighborSet (some x) =>
      decide (∃ w, z.val = some w ∧ x.2.val + 1 = w.2.val) := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
    have h' := decide_eq_decide.mp h
    dsimp only at h'
    rw [mem_neighborSet] at hz hz'
    refine Subtype.ext ?_
    dsimp only
    rcases z with _ | y <;> rcases z' with _ | y'
    · rfl
    · exfalso
      rw [spiderGraph_adj_some_none] at hz
      obtain ⟨-, h2⟩ := (spiderGraph_adj_some_some _ _).mp hz'
      rw [hs] at h'
      obtain ⟨w, hw, -⟩ := h'.mpr (by omega)
      cases hw
    · exfalso
      rw [spiderGraph_adj_some_none] at hz'
      obtain ⟨-, h2⟩ := (spiderGraph_adj_some_some _ _).mp hz
      rw [hs] at h'
      obtain ⟨w, hw, -⟩ := h'.mp (by omega)
      cases hw
    · obtain ⟨h1, h2⟩ := (spiderGraph_adj_some_some _ _).mp hz
      obtain ⟨h1', h2'⟩ := (spiderGraph_adj_some_some _ _).mp hz'
      rw [hs, hs] at h'
      refine congrArg some (sigma_ext_of_val (h1.symm.trans h1') ?_)
      by_cases hy : x.2.val + 1 = y.2.val
      · have := h'.mp hy
        omega
      · have := mt h'.mpr hy
        omega
  exact (Fintype.card_le_of_injective _ hinj).trans (by rw [Fintype.card_bool])

theorem card_spider :
    Fintype.card (Option (Σ i : Fin r, Fin (k i))) = ∑ i, k i + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]

end SpiderGraph

/-- In a graph isomorphic to a spider, at most one vertex (the centre) has degree above two. -/
theorem card_two_lt_degree_le_one_of_iso {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {r : ℕ} {k : Fin r → ℕ} (φ : T ≃g spiderGraph k) :
    #{v | 2 < T.degree v} ≤ 1 := by
  have hc : ∀ v, 2 < T.degree v → φ v = none := by
    intro v hv
    rcases hx : φ v with _ | x
    · rfl
    · have h := degree_spiderGraph_some_le (k := k) x
      rw [← hx, φ.degree_eq] at h
      omega
  refine card_le_one.mpr fun a ha b hb => φ.injective ?_
  rw [mem_filter_univ] at ha hb
  rw [hc a ha, hc b hb]

/-! ### Trees with one branching vertex are spiders -/

section Rooted

variable {V : Type*} {T : SimpleGraph V} (ρ : V)

/-- Two children of the same non-root vertex coincide when all non-root degrees are at most
two. -/
theorem par_inj_of_degree_le_two [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) :
    ∀ x y, x ≠ ρ → y ≠ ρ → par T ρ x ≠ ρ → par T ρ x = par T ρ y → x = y :=
  fun _ _ hx hy hp hxy => eq_of_par_eq hT hdeg hx hy hp hxy

/-- The number of vertices of the branch at the neighbour `e i` of the root `ρ`. -/
@[expose] noncomputable def legs [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) (i : Fin r) : ℕ :=
  #{x ∈ univ.erase ρ | top T ρ x = (e i : V)}

theorem legs_def [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) (i : Fin r) :
    legs ρ e i = #{x ∈ univ.erase ρ | top T ρ x = (e i : V)} := rfl

theorem mem_neighborFinset_top [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {w : V}
    (hw : w ≠ ρ) : top T ρ w ∈ T.neighborFinset ρ :=
  (mem_neighborFinset _ _ _).mpr (adj_top ρ hT hw)

theorem coe_apply_symm [Fintype V] [DecidableRel T.Adj] {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) {t : V} (ht : t ∈ T.neighborFinset ρ) :
    (e (e.symm ⟨t, ht⟩) : V) = t := by
  rw [Equiv.apply_symm_apply]

theorem one_le_legs [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) (i : Fin r) : 1 ≤ legs ρ e i := by
  have hadj : T.Adj ρ (e i) := (mem_neighborFinset _ _ _).mp (e i).property
  rw [legs_def]
  exact card_pos.mpr ⟨(e i : V), mem_filter.mpr ⟨mem_erase.mpr ⟨hadj.ne', mem_univ _⟩,
    top_of_dist_eq_one ρ (dist_eq_one_iff_adj.mpr hadj)⟩⟩

theorem coord_lt [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) {w : V} (hw : w ≠ ρ) :
    T.dist ρ w - 1 < legs ρ e (e.symm ⟨top T ρ w, mem_neighborFinset_top ρ hT hw⟩) := by
  have h3 : legs ρ e (e.symm ⟨top T ρ w, mem_neighborFinset_top ρ hT hw⟩) =
      #{x ∈ univ.erase ρ | top T ρ x = top T ρ w} := by
    rw [legs_def, coe_apply_symm]
  have h1 := dist_le_card_branch ρ hT w
  have h2 := dist_pos ρ hT hw
  omega

/-- The vertex of the spider corresponding to `w`: the centre for the root, and otherwise the
vertex at position `dist(ρ, w) - 1` on the leg of the branch containing `w`. -/
noncomputable def spiderCoord [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {r : ℕ} (e : Fin r ≃ T.neighborFinset ρ) (w : V) :
    Option (Σ i : Fin r, Fin (legs ρ e i)) :=
  if hw : w = ρ then none else
    some ⟨e.symm ⟨top T ρ w, mem_neighborFinset_top ρ hT hw⟩, ⟨T.dist ρ w - 1, coord_lt ρ hT e hw⟩⟩

theorem spiderCoord_root [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree)
    {r : ℕ} (e : Fin r ≃ T.neighborFinset ρ) : spiderCoord ρ hT e ρ = none := by
  simp [spiderCoord]

theorem spiderCoord_of_ne [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree)
    {r : ℕ} (e : Fin r ≃ T.neighborFinset ρ) {w : V} (hw : w ≠ ρ) :
    ∃ x, spiderCoord ρ hT e w = some x ∧ (e x.1 : V) = top T ρ w ∧
      x.2.val + 1 = T.dist ρ w := by
  refine ⟨⟨e.symm ⟨top T ρ w, mem_neighborFinset_top ρ hT hw⟩,
    ⟨T.dist ρ w - 1, coord_lt ρ hT e hw⟩⟩, ?_, coe_apply_symm ρ e _, ?_⟩
  · simp only [spiderCoord, hw, ↓reduceDIte]
  · have := dist_pos ρ hT hw
    dsimp only
    omega

theorem spiderCoord_injective [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) : Function.Injective (spiderCoord ρ hT e) := by
  intro a b hab
  by_cases ha : a = ρ
  · by_cases hb : b = ρ
    · exact ha.trans hb.symm
    · obtain ⟨y, hy, -⟩ := spiderCoord_of_ne ρ hT e hb
      rw [ha, spiderCoord_root, hy] at hab
      cases hab
  · by_cases hb : b = ρ
    · obtain ⟨x, hx, -⟩ := spiderCoord_of_ne ρ hT e ha
      rw [hb, spiderCoord_root, hx] at hab
      cases hab
    · obtain ⟨x, hx, hx1, hx2⟩ := spiderCoord_of_ne ρ hT e ha
      obtain ⟨y, hy, hy1, hy2⟩ := spiderCoord_of_ne ρ hT e hb
      rw [hx, hy, Option.some_inj] at hab
      subst hab
      exact eq_of_top_eq_of_dist_eq ρ hT (par_inj_of_degree_le_two ρ hT hdeg) x.2.val a b
        hx2.symm hy2.symm (hx1.symm.trans hy1)

theorem sum_legs [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) : ∑ i, legs ρ e i = Fintype.card V - 1 := by
  have hmaps : ((univ.erase ρ : Finset V) : Set V).MapsTo (top T ρ) (T.neighborFinset ρ) :=
    fun x hx => mem_neighborFinset_top ρ hT (mem_erase.mp (mem_coe.mp hx)).1
  rw [← card_univ, ← card_erase_of_mem (mem_univ ρ), card_eq_sum_card_fiberwise hmaps,
    ← sum_coe_sort (T.neighborFinset ρ), ← Equiv.sum_comp e]
  rfl

/-- For `a, b ≠ ρ` in a tree whose non-root degrees are at most two, `b` is the parent of `a`
if and only if `b` lies on the same branch one step closer to the root. -/
theorem eq_par_iff_of_ne [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) {a b : V} (ha : a ≠ ρ) (hb : b ≠ ρ) :
    b = par T ρ a ↔ top T ρ b = top T ρ a ∧ T.dist ρ b + 1 = T.dist ρ a := by
  constructor
  · rintro rfl
    exact ⟨top_par ρ hT ha hb, dist_par ρ hT ha⟩
  · rintro ⟨ht, hd⟩
    have h1 := dist_pos ρ hT hb
    have hp : par T ρ a ≠ ρ := fun h => by
      rw [par_eq_root_iff ρ hT ha] at h
      omega
    have h2 := dist_par ρ hT ha
    exact eq_of_top_eq_of_dist_eq ρ hT (par_inj_of_degree_le_two ρ hT hdeg) (T.dist ρ b - 1) b
      (par T ρ a) (by omega) (by omega) (ht.trans (top_par ρ hT ha hp).symm)

theorem spiderCoord_adj_of_ne [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) {a b : V} (ha : a ≠ ρ) (hb : b ≠ ρ) :
    T.Adj a b ↔ (spiderGraph (legs ρ e)).Adj (spiderCoord ρ hT e a) (spiderCoord ρ hT e b) := by
  obtain ⟨x, hx, hx1, hx2⟩ := spiderCoord_of_ne ρ hT e ha
  obtain ⟨y, hy, hy1, hy2⟩ := spiderCoord_of_ne ρ hT e hb
  have hxy : x.1 = y.1 ↔ top T ρ a = top T ρ b := by
    rw [← hx1, ← hy1]
    exact ⟨fun h => by rw [h], fun h => e.injective (Subtype.ext h)⟩
  rw [hx, hy, spiderGraph_adj_some_some, adj_iff_par ρ hT, eq_par_iff_of_ne ρ hT hdeg ha hb,
    eq_par_iff_of_ne ρ hT hdeg hb ha, hxy]
  constructor
  · rintro (⟨-, ht, hd⟩ | ⟨-, ht, hd⟩)
    · exact ⟨ht.symm, Or.inr (by omega)⟩
    · exact ⟨ht, Or.inl (by omega)⟩
  · rintro ⟨ht, hd | hd⟩
    · exact Or.inr ⟨hb, ht, by omega⟩
    · exact Or.inl ⟨ha, ht.symm, by omega⟩

theorem spiderCoord_adj [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) {r : ℕ} (e : Fin r ≃ T.neighborFinset ρ) (a b : V) :
    T.Adj a b ↔ (spiderGraph (legs ρ e)).Adj (spiderCoord ρ hT e a) (spiderCoord ρ hT e b) := by
  by_cases ha : a = ρ
  · by_cases hb : b = ρ
    · rw [ha, hb, spiderCoord_root]
      exact iff_of_false (T.irrefl) not_spiderGraph_adj_none_none
    · obtain ⟨y, hy, -, hy2⟩ := spiderCoord_of_ne ρ hT e hb
      rw [ha, spiderCoord_root, hy, spiderGraph_adj_none_some, ← dist_eq_one_iff_adj]
      constructor <;> intro h <;> omega
  · by_cases hb : b = ρ
    · obtain ⟨x, hx, -, hx2⟩ := spiderCoord_of_ne ρ hT e ha
      rw [hb, spiderCoord_root, hx, spiderGraph_adj_some_none, adj_comm, ← dist_eq_one_iff_adj]
      constructor <;> intro h <;> omega
    · exact spiderCoord_adj_of_ne ρ hT hdeg e ha hb

/-- A tree rooted at `ρ` in which every other vertex has degree at most two is isomorphic to the
spider whose legs are the branches at `ρ`. -/
theorem nonempty_iso_spiderGraph [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) {r : ℕ}
    (e : Fin r ≃ T.neighborFinset ρ) : Nonempty (T ≃g spiderGraph (legs ρ e)) := by
  have hcard : Fintype.card V = Fintype.card (Option (Σ i : Fin r, Fin (legs ρ e i))) := by
    rw [card_spider, sum_legs ρ hT e]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨ρ⟩
    omega
  have hbij : Function.Bijective (spiderCoord ρ hT e) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨spiderCoord_injective ρ hT hdeg e, hcard⟩
  exact ⟨⟨Equiv.ofBijective _ hbij, fun {a b} => (spiderCoord_adj ρ hT hdeg e a b).symm⟩⟩

/-- A tree with a vertex `ρ` of degree at least three such that all other vertices have degree
at most two is a spider. -/
theorem isSpider_of [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {ρ : V}
    (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) (h3 : 3 ≤ T.degree ρ) : IsSpider T := by
  classical
  refine ⟨#(T.neighborFinset ρ), by rwa [card_neighborFinset_eq_degree], legs ρ
    (T.neighborFinset ρ).equivFin.symm, one_le_legs ρ _, nonempty_iso_spiderGraph ρ hT hdeg _⟩

end Rooted

/-- A tree of order at least three has at most one vertex of degree greater than two if and only
if it is a path or a spider. -/
theorem card_two_lt_le_one_iff {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    #{v | 2 < T.degree v} ≤ 1 ↔ IsPathGraph T ∨ IsSpider T := by
  constructor
  · intro h
    by_cases hall : ∀ v, T.degree v ≤ 2
    · exact Or.inl ((isPathGraph_iff hT (by omega)).mpr hall)
    · right
      obtain ⟨ρ, hρ⟩ := not_forall.mp hall
      refine isSpider_of hT (ρ := ρ) (fun w hw => ?_) (by omega)
      by_contra hw2
      exact hw (card_le_one.mp h w ((mem_filter_univ w).mpr (by omega)) ρ
        ((mem_filter_univ ρ).mpr (by omega)))
  · rintro (hP | ⟨r, -, k, -, ⟨φ⟩⟩)
    · have h := (isPathGraph_iff hT (by omega)).mp hP
      exact card_le_one.mpr fun a ha _ _ =>
        absurd ((mem_filter_univ a).mp ha) (not_lt.mpr (h a))
    · exact card_two_lt_degree_le_one_of_iso φ

/-! ### Isomorphism invariance and `S_{2,2,2}` -/

/-- The sigma index is invariant under graph isomorphism. -/
theorem sigma_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') :
    sigma G = sigma G' := by
  have key : 2 * sigma G = 2 * sigma G' := by
    rw [two_mul_sigma G, two_mul_sigma G']
    refine Fintype.sum_equiv φ.toEquiv _ _ fun u => ?_
    rw [neighborFinset_eq_filter, neighborFinset_eq_filter, sum_filter, sum_filter]
    exact Fintype.sum_equiv φ.toEquiv _ _ fun v => by
      simp only [RelIso.coe_fn_toEquiv, Iso.map_adj_iff, Iso.degree_eq]
  omega

/-- The spider `S_{2,2,2}` of Figure 1 has `7` vertices. -/
theorem card_spider222 : Fintype.card (Option (Σ i : Fin 3, Fin (![2, 2, 2] i))) = 7 := by
  decide

/-- The spider `S_{2,2,2}` has maximum degree `3`. -/
theorem maxDegree_spider222 : (spiderGraph ![2, 2, 2]).maxDegree = 3 := by decide

/-- The spider `S_{2,2,2}` has sigma index `6`. -/
theorem sigma_spider222 : sigma (spiderGraph ![2, 2, 2]) = 6 := by decide

/-- A graph isomorphic to `S_{2,2,2}` has `7` vertices, maximum degree `3` and sigma index
`6`. -/
theorem facts_of_iso_spider222 {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (φ : T ≃g spiderGraph ![2, 2, 2]) :
    Fintype.card V = 7 ∧ T.maxDegree = 3 ∧ sigma T = 6 :=
  ⟨(Fintype.card_congr φ.toEquiv).trans card_spider222,
    (Iso.maxDegree_eq φ).trans maxDegree_spider222, (sigma_eq_of_iso φ).trans sigma_spider222⟩

end Papers.arxiv_2612_31391
