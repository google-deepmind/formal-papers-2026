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

public import Papers.arxiv_2612_40165.Cube.Enumerations

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A cube is a prism over any chosen facet

Use the unique fixed coordinate of the chosen facet as the new
interval coordinate. Its orientation is chosen so that the bottom
map is the literal inclusion, even for an arbitrary cube labelling.
This identity is needed to glue all subfaces correctly.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Cube

/-- A prism decomposition fixing the entire lower copy pointwise. -/
def PrismOver {α : Type*} [PartialOrder α] (a : α) : Prop :=
  ∃ e : {b : α // b ≤ a} × StackingLayer ≃o α,
    ∀ x, e (x, .lower) = x.val

theorem PrismOver.pullback {α β : Type*} [PartialOrder α] [PartialOrder β]
    {a : α} (e : α ≃o β) (h : PrismOver (e a)) : PrismOver a := by
  obtain ⟨p, hp⟩ := h
  let r : {x : α // x ≤ a} ≃o {y : β // y ≤ e a} := {
    toFun x := ⟨e x.val, e.monotone x.property⟩
    invFun y := ⟨e.symm y.val, by
      simpa only [e.symm_apply_apply] using e.symm.monotone y.property⟩
    left_inv x := Subtype.ext (e.symm_apply_apply _)
    right_inv y := Subtype.ext (e.apply_symm_apply _)
    map_rel_iff' := e.map_rel_iff }
  refine ⟨(prodOrderIso r (OrderIso.refl _)).trans (p.trans e.symm), ?_⟩
  intro x
  change e.symm (p (r x, .lower)) = x.val
  rw [hp]
  exact e.symm_apply_apply _

/-- Match the three prism layers with fixed and free states of the new coordinate. -/
def orientedLayer (b : Bool) : StackingLayer ≃o FaceCoordinate where
  toFun l := match l with
    | .lower => .fixed b
    | .upper => .fixed (!b)
    | .side => .free
  invFun v := match v with
    | .free => .side
    | .fixed a => if a = b then .lower else .upper
  left_inv l := by cases b <;> cases l <;> rfl
  right_inv v := by
    cases v with
    | free => rfl
    | fixed a => cases b <;> cases a <;> rfl
  map_rel_iff' := by
    intro x y
    cases b <;> cases x <;> cases y <;> simp

variable {d n : ℕ}

theorem prism_of_fixed_coord (p : FaceCode d) (i : Fin d) (b : Bool)
    (hi : p i = .fixed b) (ho : ∀ j, j ≠ i → p j = .free) : PrismOver p := by
  let q := orientedLayer b
  let T := {r : FaceCode d // r ≤ p}
  have he (r : T) : r.val i = .fixed b :=
    (FaceCoordinate.le_fixed_iff _ _).mp ((r.property i).trans_eq hi)
  let f (z : T × StackingLayer) := Function.update z.1.val i (q z.2)
  let g (r : FaceCode d) : T × StackingLayer :=
    (⟨Function.update r i (.fixed b), fun j => by
      by_cases hj : j = i
      · subst j
        simp [hi]
      · rw [ho j hj]
        exact FaceCoordinate.le_free _⟩, q.symm (r i))
  have hl : Function.LeftInverse g f := by
    rintro ⟨r, l⟩
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        simp only [g, f, Function.update_self, he]
      · simp only [g, f, Function.update_of_ne hj]
    · simp [g, f]
  have hr : Function.RightInverse g f := by
    intro r
    funext j
    by_cases hj : j = i
    · subst j
      simp [g, f]
    · simp [g, f, hj]
  have hm (x y : T × StackingLayer) : f x ≤ f y ↔ x ≤ y := by
    constructor
    · intro h
      constructor
      · intro j
        by_cases hj : j = i
        · subst j
          rw [he, he]
        · simpa only [f, Function.update_of_ne hj] using h j
      · exact q.le_iff_le.mp (by simpa only [f, Function.update_self] using h i)
    · intro h j
      by_cases hj : j = i
      · subst j
        simpa only [f, Function.update_self] using q.monotone h.2
      · simpa only [f, Function.update_of_ne hj] using h.1 j
  refine ⟨{ toFun := f, invFun := g, left_inv := hl, right_inv := hr, map_rel_iff' := hm _ _ }, ?_⟩
  intro r
  change f (r, .lower) = r.val
  funext j
  by_cases hj : j = i
  · subst j
    rw [he]
    exact Function.update_self _ _ _
  · exact Function.update_of_ne hj _ _

theorem prism_of_facet_code (p : FaceCode d) (hd : (freeCoords p).card + 1 = d) :
    PrismOver p := by
  have hc : (freeCoords p)ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hfree (j : Fin d) : p j ≠ .free ↔ j = i := by
    simpa only [Finset.mem_compl, mem_freeCoords, Finset.mem_singleton] using
      (show j ∈ (freeCoords p)ᶜ ↔ j ∈ ({i} : Finset (Fin d)) by rw [hi])
  cases he : p i with
  | free => exact ((hfree i).mpr rfl he).elim
  | fixed b =>
    exact prism_of_fixed_coord p i b he fun j hj => by_contra fun hn => hj ((hfree j).mp hn)

theorem prism_of_cube {P : ConvexPolytope n} (F : FacetType P)
    (hd : 1 ≤ P.dim) (hc : CombinatoriallyEquivalent P (standardCube P.dim)) :
    PrismOver F.val := by
  obtain ⟨e⟩ := hc
  apply PrismOver.pullback (e.trans (cubeFacesOrderIso P.dim hd))
  apply prism_of_facet_code
  rw [OrderIso.trans_apply, ← cubeFacesOrderIso_dim, faceOrderIso_dimension]
  exact F.property

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
