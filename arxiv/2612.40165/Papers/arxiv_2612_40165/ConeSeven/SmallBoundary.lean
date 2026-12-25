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

public import Papers.arxiv_2612_40165.ConeSeven.FacetCharts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The minimum number of vertices of a cubical polytope

Fix a facet `F`. The two sides of any one coordinate of `F` give two
neighbouring facets. If the total vertex count is at most that of the cube,
these two neighbours partition all the vertices.

Indeed, neighbours in two different directions must meet outside `F`.
Otherwise they exhaust the exterior vertices. In a third neighbouring
facet, both must then meet the exterior half. Flipping across its common
ridge with `F` sends a point in all four facets to the forbidden exterior
intersection. The same matching argument now shows that opposite
neighbours are disjoint. It also labels the second layer of vertices when
equality holds.
-/

noncomputable section

namespace Cubical.FacetCharts

open Cube

variable {d : ℕ} {I V : Type*} (C : FacetCharts d I V)

private theorem third_coordinate (hd : 2 ≤ d) (i j : Fin (d + 1)) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  have h : ({i, j} : Finset (Fin (d + 1))).card < (Finset.univ : Finset (Fin (d + 1))).card := by
    have := Finset.card_insert_le i ({j} : Finset (Fin (d + 1)))
    rw [Finset.card_singleton] at this
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨k, by simpa using hk⟩

private theorem exterior_card [DecidableEq V] (F : I) (i : Fin (d + 1)) (b : Bool) :
    (C.verts (C.side F i b) \ C.verts F).card = 2 ^ d := by
  have h := Finset.card_sdiff_add_card_inter (C.verts (C.side F i b)) (C.verts F)
  rw [Finset.inter_comm, C.ridge_card, C.card, pow_succ] at h
  omega

/-- If `G` meets the ridge `F ∩ K` and differs from `K`, then some vertex
of `K` outside `F` is missing from `G`. -/
private theorem not_contained {F G : I} {k : Fin (d + 1)} {b : Bool}
    (hne : G ≠ C.side F k b)
    (hin : ∃ v, v ∈ C.verts (C.side F k b) ∧ v ∈ C.verts F ∧ v ∈ C.verts G) :
    ∃ v, v ∈ C.verts (C.side F k b) ∧ v ∉ C.verts F ∧ v ∉ C.verts G := by
  classical
  let K := C.side F k b
  obtain ⟨x, hx, hxF, hxG⟩ := hin
  by_contra! h
  have hs : C.verts K \ C.verts F ⊂ C.verts K ∩ C.verts G := by
    constructor
    · intro v hv
      obtain ⟨hvK, hvF⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_inter.mpr ⟨hvK, h v hvK hvF⟩
    · intro hsub
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_inter.mpr ⟨hx, hxG⟩))).2 hxF
  exact (not_lt_of_ge (C.inter_le hne))
    ((C.exterior_card F k b).symm.trans_lt (Finset.card_lt_card hs))

variable [Fintype V]

private theorem exterior_cover (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) (i j : Fin (d + 1)) (a b : Bool)
    (hdis : ∀ x, x ∈ C.verts (C.side F i a) → x ∈ C.verts (C.side F j b) → x ∈ C.verts F)
    {x : V} (hx : x ∉ C.verts F) :
    x ∈ C.verts (C.side F i a) ∨ x ∈ C.verts (C.side F j b) := by
  classical
  let A := C.verts (C.side F i a) \ C.verts F
  let B := C.verts (C.side F j b) \ C.verts F
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨hyi, hyn⟩ := Finset.mem_sdiff.mp hy
    exact hyn (hdis y hyi (Finset.mem_sdiff.mp hz).1)
  have hf : Disjoint (C.verts F) (A ∪ B) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_sdiff.mp h).2 hy
  have he : C.verts F ∪ (A ∪ B) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_union_of_disjoint hf, Finset.card_union_of_disjoint hab,
      C.card, show A.card = 2 ^ d from C.exterior_card F i a,
      show B.card = 2 ^ d from C.exterior_card F j b]
    rw [pow_succ, pow_succ] at hsmall
    rw [pow_succ]
    omega
  have hx' : x ∈ C.verts F ∪ (A ∪ B) := he.symm ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp ((Finset.mem_union.mp hx').resolve_left hx) with ha | hb
  · exact Or.inl (Finset.mem_sdiff.mp ha).1
  · exact Or.inr (Finset.mem_sdiff.mp hb).1

/-- Two transverse neighbours of one facet intersect on both sides. -/
theorem transverse (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) {i j : Fin (d + 1)} (hij : i ≠ j) (a b : Bool) :
    C.Crosses (C.side F i a) F (C.side F j b) := by
  classical
  obtain ⟨k, hki, hkj⟩ := third_coordinate hd i j
  let s : Vertex (d + 1) := Function.update (fun _ => b) i a
  let x := (C.chart F s).val
  have hxF : x ∈ C.verts F := (C.chart F s).property
  have hxi : x ∈ C.verts (C.side F i a) := by simp [x, s]
  have hxj : x ∈ C.verts (C.side F j b) := by simp [x, s, hij.symm]
  have hxk : x ∈ C.verts (C.side F k (s k)) := (C.mem_side F k _ s).mpr rfl
  refine ⟨⟨x, hxi, hxF, hxj⟩, ?_⟩
  by_contra! h
  have hcov {u : V} (hu : u ∉ C.verts F) := C.exterior_cover hsmall F i j a b
    (fun y hyi hyj => Classical.byContradiction fun hy => h y hyi hy hyj) hu
  obtain ⟨u, huk, huF, hui⟩ := C.not_contained
    (fun he => hki (C.side_index he.symm)) ⟨x, hxk, hxF, hxi⟩
  obtain ⟨v, hvk, hvF, hvj⟩ := C.not_contained
    (fun he => hkj (C.side_index he.symm)) ⟨x, hxk, hxF, hxj⟩
  obtain ⟨y, _, hy, hmatch⟩ :=
    C.flip_across (C.side_ne F k (s k)) (C.ridge_card F k (s k)) hxk
  have hyi := (hmatch _ ⟨⟨x, hxk, hxF, hxi⟩, v, hvk, hvF,
    (hcov hvF).resolve_right hvj⟩).mpr hxi
  have hyj := (hmatch _ ⟨⟨x, hxk, hxF, hxj⟩, u, huk, huF,
    (hcov huF).resolve_left hui⟩).mpr hxj
  exact h y hyi (fun h => hy.mp h hxF) hyj

/-- Match a point of a side back into the base facet, keeping all transverse
side incidences. -/
private theorem match_to_base (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) (i : Fin (d + 1)) (a : Bool) {x : V} (hx : x ∈ C.verts (C.side F i a)) :
    ∃ y, y ∈ C.verts F ∧ ∀ j, j ≠ i → ∀ b,
      (y ∈ C.verts (C.side F j b) ↔ x ∈ C.verts (C.side F j b)) := by
  classical
  by_cases hxF : x ∈ C.verts F
  · exact ⟨x, hxF, fun _ _ _ => Iff.rfl⟩
  obtain ⟨y, _, hy, hmatch⟩ := C.flip_across (C.side_ne F i a) (C.ridge_card F i a) hx
  exact ⟨y, hy.mpr hxF, fun j hji b => hmatch _ (C.transverse hd hsmall F hji.symm a b)⟩

/-- Opposite neighbours are disjoint. A common point could be matched back
to the base through a transverse side, where opposite membership is impossible. -/
theorem opposite_disjoint (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) (i : Fin (d + 1)) (a : Bool) :
    Disjoint (C.verts (C.side F i a)) (C.verts (C.side F i (!a))) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨j, hji, _⟩ := third_coordinate hd i i
  obtain ⟨y, hy, hxy⟩ := C.match_to_base hd hsmall F i a hx
  obtain ⟨s, hs⟩ := (C.chart F).surjective ⟨y, hy⟩
  have hxj : x ∈ C.verts (C.side F j (s j)) := by
    apply (hxy j hji _).mp
    rw [← show (C.chart F s).val = y from congrArg Subtype.val hs, C.mem_side]
  obtain ⟨z, hz, hxz⟩ := C.match_to_base hd hsmall F j (s j) hxj
  exact (C.side_partition F i a hz).mp ((hxz i hji.symm _).mpr hx')
    ((hxz i hji.symm _).mpr hx)

include C in
/-- Every nonempty family of cubical facet charts in dimension `d + 2 ≥ 4`
has at least the vertices of a cube. -/
theorem vertex_minimum (hd : 2 ≤ d) (F : I) : 2 ^ (d + 2) ≤ Fintype.card V := by
  classical
  by_contra! h
  have hdis := C.opposite_disjoint hd h.le F 0 false
  have hle := Finset.card_le_univ
    (C.verts (C.side F 0 false) ∪ C.verts (C.side F 0 (!false)))
  rw [Finset.card_union_of_disjoint hdis, C.card, C.card] at hle
  rw [pow_succ] at h
  omega

/-- At the vertex minimum the two opposite neighbours form a partition
of the entire vertex set. -/
theorem opposite_cover (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) (i : Fin (d + 1)) (a : Bool) (x : V) :
    x ∈ C.verts (C.side F i (!a)) ↔ x ∉ C.verts (C.side F i a) := by
  classical
  have hdis := C.opposite_disjoint hd hsmall F i a
  refine ⟨fun h h' => Finset.disjoint_left.mp hdis h' h, fun h => ?_⟩
  have he : C.verts (C.side F i a) ∪ C.verts (C.side F i (!a)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdis, C.card, C.card]
    rw [pow_succ] at hsmall
    omega
  exact (Finset.mem_union.mp (show x ∈ C.verts (C.side F i a) ∪ C.verts (C.side F i (!a))
    from he.symm ▸ Finset.mem_univ _)).resolve_left h

/-- Across the base facet, match a labelled point to a point with the same
side incidences in the exterior layer. -/
private theorem match_to_exterior (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) (s : Vertex (d + 1)) :
    ∃ y, y ∉ C.verts F ∧ ∀ i, y ∈ C.verts (C.side F i (s i)) := by
  classical
  have hx := (C.mem_side F 0 (s 0) s).mpr rfl
  obtain ⟨y, hy, hyF, hm⟩ := C.flip_across (C.side_ne F 0 (s 0)) (C.ridge_card F 0 (s 0)) hx
  refine ⟨y, fun h => hyF.mp h (C.chart F s).property, fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    exact hy
  exact (hm _ (C.transverse hd hsmall F (Ne.symm hi) _ (s i))).mpr ((C.mem_side F i _ s).mpr rfl)

private theorem layer_coordinates (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (F : I) :
    ∃ e : V ≃ Vertex (d + 2),
      (∀ x, x ∈ C.verts F ↔ e x 0 = true) ∧
      ∀ i b x, x ∈ C.verts (C.side F i b) ↔ e x i.succ = b := by
  classical
  let f (x : V) : Vertex (d + 2) := Fin.cons (α := fun _ => Bool)
    (decide (x ∈ C.verts F)) (fun i => decide (x ∈ C.verts (C.side F i true)))
  have hb (x : V) : x ∈ C.verts F ↔ f x 0 = true := by simp [f]
  have hs (i : Fin (d + 1)) (b : Bool) (x : V) :
      x ∈ C.verts (C.side F i b) ↔ f x i.succ = b := by
    cases b with
    | true => simp [f]
    | false => simpa [f] using C.opposite_cover hd hsmall F i true x
  have hsurj : Function.Surjective f := by
    intro t
    let s : Vertex (d + 1) := fun i => t i.succ
    cases ht : t 0 with
    | true =>
      refine ⟨(C.chart F s).val, funext (Fin.cases ?_ ?_)⟩
      · rw [ht]
        exact (hb _).mp (C.chart F s).property
      · intro i
        exact (hs i (s i) _).mp ((C.mem_side F _ _ _).mpr rfl)
    | false =>
      obtain ⟨y, hy, hm⟩ := C.match_to_exterior hd hsmall F s
      refine ⟨y, funext (Fin.cases ?_ ?_)⟩
      · rw [ht]
        exact Bool.eq_false_iff.mpr (fun h => hy ((hb y).mpr h))
      · intro i
        exact (hs i (s i) _).mp (hm i)
  have heq : Fintype.card V = Fintype.card (Vertex (d + 2)) := by
    rw [card_vertex]
    exact le_antisymm hsmall (C.vertex_minimum hd F)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, heq⟩),
    hb, hs⟩

omit [Fintype V] in
private theorem side_of_partition {F H G : I}
    (hpart : ∀ x, x ∈ C.verts H ↔ x ∉ C.verts F) (hf : G ≠ F) (hh : G ≠ H) :
    ∃ i b, G = C.side F i b := by
  classical
  have he : C.verts G \ C.verts F = C.verts H ∩ C.verts G := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, hpart, and_comm]
  have hc := Finset.card_sdiff_add_card_inter (C.verts G) (C.verts F)
  rw [he, Finset.inter_comm (C.verts G), C.card, pow_succ] at hc
  have h1 := C.inter_le hf
  have h2 := C.inter_le hh
  exact C.eq_side hf (by omega)

/-- At the vertex minimum the entire facet incidence matrix is that of a
cube. Both directions are explicit so the conclusion can be transported
to geometric face orders. -/
theorem cube_incidence (hd : 2 ≤ d) (hsmall : Fintype.card V ≤ 2 ^ (d + 2))
    (B : I) :
    ∃ e : V ≃ Vertex (d + 2),
      (∀ G, ∃ i b, ∀ x, x ∈ C.verts G ↔ e x i = b) ∧
      ∀ i b, ∃ G, ∀ x, x ∈ C.verts G ↔ e x i = b := by
  let F := C.side B 0 true
  let H := C.side B 0 false
  have hp : ∀ x, x ∈ C.verts H ↔ x ∉ C.verts F := C.opposite_cover hd hsmall B 0 true
  obtain ⟨e, hf, hs⟩ := C.layer_coordinates hd hsmall F
  have hh (x : V) : x ∈ C.verts H ↔ e x 0 = false := by rw [hp, hf, Bool.not_eq_true]
  refine ⟨e, fun G => ?_, ?_⟩
  · by_cases hGF : G = F
    · exact ⟨0, true, hGF.symm ▸ hf⟩
    by_cases hGH : G = H
    · exact ⟨0, false, hGH.symm ▸ hh⟩
    obtain ⟨i, b, hg⟩ := C.side_of_partition hp hGF hGH
    exact ⟨i.succ, b, hg.symm ▸ hs i b⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · intro b
      cases b
      · exact ⟨H, hh⟩
      · exact ⟨F, hf⟩
    · intro j b
      exact ⟨C.side F j b, hs j b⟩

end Cubical.FacetCharts

end
end Papers.arxiv_2612_40165
