/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Cube.Labels

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Coordinates on the facets of a cubical polytope

Use the vertices of each facet as its local binary chart. The intersection
with a second facet, when nonempty, is a subcube. Every side of a chart
has exactly one adjacent facet. Both properties are proved geometrically
when these charts are constructed from a polytope.

The matching across a side preserves membership in *any* other face of
the chart meeting both halves. This is the key to the small-vertex argument.
-/

noncomputable section

namespace Cubical

open Cube

/-- Coordinate data on facets of dimension `d + 1`. -/
structure FacetCharts (d : ℕ) (I V : Type*) where
  /-- The vertex set of each facet, in the common vertex type. -/
  verts : I → Finset V
  /-- The vertices distinguish the facets. -/
  distinct : Function.Injective verts
  /-- A bijective labelling by the vertices of a standard cube. -/
  chart : ∀ F, Vertex (d + 1) ≃ ↥(verts F)
  /-- Each nonempty intersection with another facet is a coordinate face. -/
  trace : ∀ F G, (∃ x, x ∈ verts F ∧ x ∈ verts G) →
    ∃ (s : Vertex (d + 1)) (A : Finset (Fin (d + 1))),
      ∀ t, (chart F t).val ∈ verts G ↔ t ∈ FaceAt s A
  /-- Each side of the cube is shared with exactly one other facet. -/
  adjacent : ∀ F (i : Fin (d + 1)) b,
    ∃! G, ∀ t, (chart F t).val ∈ verts G ↔ t i = b

namespace FacetCharts

variable {d : ℕ} {I V : Type*} (C : FacetCharts d I V)

theorem card (F : I) : (C.verts F).card = 2 ^ (d + 1) := by
  simpa only [Fintype.card_coe, card_vertex] using Fintype.card_congr (C.chart F).symm

/-- The other facet meeting `F` in the side `i = b`. -/
def side (F : I) (i : Fin (d + 1)) (b : Bool) : I :=
  (C.adjacent F i b).exists.choose

@[simp] theorem mem_side (F : I) (i : Fin (d + 1)) (b : Bool) (x : Vertex (d + 1)) :
    (C.chart F x).val ∈ C.verts (C.side F i b) ↔ x i = b :=
  (C.adjacent F i b).exists.choose_spec x

theorem side_ne (F : I) (i : Fin (d + 1)) (b : Bool) : C.side F i b ≠ F := by
  intro heq
  have h := (C.mem_side F i b (fun _ => !b)).mp (by rw [heq]; exact (C.chart F _).property)
  exact (Bool.not_eq_self b).mp h

theorem side_index {F : I} {i j : Fin (d + 1)} {a b : Bool}
    (h : C.side F i a = C.side F j b) : i = j := by
  by_contra hij
  let s : Vertex (d + 1) := Function.update (fun _ => !b) i a
  have hs : (C.chart F s).val ∈ C.verts (C.side F i a) := by simp [s]
  rw [h, C.mem_side] at hs
  simp [s, Ne.symm hij] at hs

theorem side_bit {F : I} {i : Fin (d + 1)} {a b : Bool}
    (h : C.side F i a = C.side F i b) : a = b := by
  have hs := (C.mem_side F i a (fun _ => a)).mpr rfl
  rw [h, C.mem_side] at hs
  exact hs

theorem side_partition (F : I) (i : Fin (d + 1)) (a : Bool) {x : V}
    (hx : x ∈ C.verts F) :
    x ∈ C.verts (C.side F i (!a)) ↔ x ∉ C.verts (C.side F i a) := by
  obtain ⟨s, hs⟩ := (C.chart F).surjective ⟨x, hx⟩
  rw [← show (C.chart F s).val = x from congrArg Subtype.val hs,
    C.mem_side, C.mem_side]
  cases a <;> cases s i <;> decide

/-- Distinguish the two halves of one chart by flipping the indicated bit. -/
private theorem half_card (i : Fin (d + 1)) (b : Bool) :
    Fintype.card {s : Vertex (d + 1) // s i = b} = 2 ^ d := by
  let t : {s : Vertex (d + 1) // s i = b} ≃ {s : Vertex (d + 1) // s i ≠ b} := {
    toFun s := ⟨flip s i, by simp [s.property]⟩
    invFun s := ⟨flip s i, matched_across_ridge _ _ _ s.property⟩
    left_inv s := Subtype.ext (flip_flip _ _)
    right_inv s := Subtype.ext (flip_flip _ _) }
  have h := Fintype.card_congr t
  have hsum := Fintype.card_subtype_compl (fun s : Vertex (d + 1) => s i = b)
  have htotal :
      Fintype.card {s : Vertex (d + 1) // s i = b} +
      Fintype.card {s : Vertex (d + 1) // s i = b} = 2 ^ d * 2 :=
    calc
      _ = Fintype.card (Vertex (d + 1)) := by
        conv_lhs => lhs; rw [h.trans hsum]
        exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
      _ = _ := by rw [card_vertex, pow_succ]
  omega

variable [DecidableEq V]

theorem ridge_card (F : I) (i : Fin (d + 1)) (b : Bool) :
    (C.verts F ∩ C.verts (C.side F i b)).card = 2 ^ d := by
  let G := C.side F i b
  let e : {s : Vertex (d + 1) // s i = b} ≃ ↥(C.verts F ∩ C.verts G : Finset V) := {
    toFun s := ⟨(C.chart F s).val, Finset.mem_inter.mpr
      ⟨(C.chart F s).property, (C.mem_side F i b _).mpr s.property⟩⟩
    invFun x := by
      let u : ↥(C.verts F) := ⟨x.val, (Finset.mem_inter.mp x.property).1⟩
      refine ⟨(C.chart F).symm u, (C.mem_side F i b _).mp ?_⟩
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_inter.mp x.property).2
    left_inv s := Subtype.ext ((C.chart F).symm_apply_apply _)
    right_inv x := by
      let u : ↥(C.verts F) := ⟨x.val, (Finset.mem_inter.mp x.property).1⟩
      apply Subtype.ext
      exact congrArg (fun z : ↥(C.verts F) => z.val) ((C.chart F).apply_symm_apply u) }
  simpa only [Fintype.card_coe, half_card, G] using Fintype.card_congr e.symm

/-- A nonempty proper trace is contained in at least one side. -/
theorem inter_subset_side {F G : I} (hne : G ≠ F)
    (h : (C.verts F ∩ C.verts G).Nonempty) :
    ∃ i b, C.verts F ∩ C.verts G ⊆ C.verts F ∩ C.verts (C.side F i b) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨s, A, ha⟩ := C.trace F G ⟨x, Finset.mem_inter.mp hx⟩
  have hex : ∃ i, i ∉ A := by
    by_contra! h
    apply hne
    apply C.distinct
    symm
    apply Finset.eq_of_subset_of_card_le _ (by rw [C.card, C.card])
    intro y hy
    obtain ⟨t, ht⟩ := (C.chart F).surjective ⟨y, hy⟩
    rw [← show (C.chart F t).val = y from congrArg Subtype.val ht]
    exact (ha _).mpr fun j hj => (hj (h j)).elim
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, s i, fun y hy => ?_⟩
  obtain ⟨hyF, hyG⟩ := Finset.mem_inter.mp hy
  obtain ⟨t, ht⟩ := (C.chart F).surjective ⟨y, hyF⟩
  have he : (C.chart F t).val = y := congrArg Subtype.val ht
  rw [← he] at hyG
  refine Finset.mem_inter.mpr ⟨hyF, ?_⟩
  rw [← he, C.mem_side]
  exact (ha t).mp hyG i hi

theorem inter_le {F G : I} (hne : G ≠ F) : (C.verts F ∩ C.verts G).card ≤ 2 ^ d := by
  rcases (C.verts F ∩ C.verts G).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨i, b, hs⟩ := C.inter_subset_side hne h
  exact (Finset.card_le_card hs).trans_eq (C.ridge_card F i b)

/-- A second facet meets the first in a ridge exactly in the maximal
intersection case. -/
theorem eq_side {F G : I} (hne : G ≠ F)
    (h : (C.verts F ∩ C.verts G).card = 2 ^ d) : ∃ i b, G = C.side F i b := by
  have hp : (C.verts F ∩ C.verts G).Nonempty :=
    Finset.card_pos.mp (h.symm ▸ pow_pos (by decide : 0 < 2) d)
  obtain ⟨i, b, hs⟩ := C.inter_subset_side hne hp
  have he := Finset.eq_of_subset_of_card_le hs (by rw [h, C.ridge_card])
  refine ⟨i, b, (C.adjacent F i b).unique ?_ (C.mem_side F i b)⟩
  intro s
  have hr := Finset.ext_iff.mp he (C.chart F s).val
  simpa only [Finset.mem_inter, (C.chart F s).property, true_and, C.mem_side] using hr

/-- A facet cutting the chart on both sides of the common ridge. -/
def Crosses (K F G : I) : Prop :=
  (∃ x, x ∈ C.verts K ∧ x ∈ C.verts F ∧ x ∈ C.verts G) ∧
  ∃ x, x ∈ C.verts K ∧ x ∉ C.verts F ∧ x ∈ C.verts G

/-- Within `K`, moving perpendicularly across the side shared with `F`
preserves every trace meeting both halves. -/
theorem flip_across {K F : I} (hne : K ≠ F)
    (hr : (C.verts F ∩ C.verts K).card = 2 ^ d) {x : V} (hx : x ∈ C.verts K) :
    ∃ y, y ∈ C.verts K ∧ (y ∈ C.verts F ↔ x ∉ C.verts F) ∧
      ∀ G, C.Crosses K F G → (y ∈ C.verts G ↔ x ∈ C.verts G) := by
  obtain ⟨i, b, rfl⟩ := C.eq_side hne.symm (by rw [Finset.inter_comm, hr])
  obtain ⟨s, hs⟩ := (C.chart K).surjective ⟨x, hx⟩
  have hsx : (C.chart K s).val = x := congrArg Subtype.val hs
  rw [← hsx]
  refine ⟨(C.chart K (flip s i)).val, (C.chart K _).property, ?_, ?_⟩
  · rw [C.mem_side, C.mem_side, flip_same]
    cases s i <;> cases b <;> decide
  intro G hG
  obtain ⟨⟨u, hu, hua, huG⟩, v, hv, hva, hvG⟩ := hG
  obtain ⟨t, A, hA⟩ := C.trace K G ⟨u, hu, huG⟩
  obtain ⟨p, hp⟩ := (C.chart K).surjective ⟨u, hu⟩
  obtain ⟨q, hq⟩ := (C.chart K).surjective ⟨v, hv⟩
  rw [← show (C.chart K p).val = u from congrArg Subtype.val hp] at hua huG
  rw [← show (C.chart K q).val = v from congrArg Subtype.val hq] at hva hvG
  rw [C.mem_side] at hua hva
  have hi : i ∈ A := by
    by_contra h
    exact hva (((hA q).mp hvG i h).trans (((hA p).mp huG i h).symm.trans hua))
  rw [hA, hA]
  constructor
  · intro hm j hj
    rw [← flip_other s i j (fun h => hj (h.symm ▸ hi))]
    exact hm j hj
  · intro hm j hj
    rw [flip_other s i j (fun h => hj (h.symm ▸ hi))]
    exact hm j hj

end FacetCharts

end Cubical

end
end Papers.arxiv_2612_40165
