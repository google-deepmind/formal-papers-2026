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

public import Papers.arxiv_2612_40165.Manifolds.ColourCover
public import Papers.arxiv_2612_40165.Manifolds.OrderCohomologyEquiv

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Local structure of the colouring cover

Every original cell has exactly two lifts. Fixing one of the lifts identifies
its entire coface order with that of the original cell. The latter observation
transports the cohomology in every degree.
-/

noncomputable section

namespace Cubical.PL.CubeComplex

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

namespace ColourCover

theorem isLift_cell (X : K.colourCover.Cell) : IsLift K X.val :=
  (mem_liftedFaces K).mp X.property

/-- Project a lifted cell to the underlying complex. -/
def down (X : K.colourCover.Cell) : K.Cell := ⟨project X.val, (isLift_cell K X).1⟩

/-- Lift a cell with the given parity offset. -/
def up (F : K.Cell) (i : ZMod 2) : K.colourCover.Cell :=
  ⟨liftAt K F i, (mem_liftedFaces K).mpr (isLift_liftAt K F i)⟩

@[simp] theorem down_up (F : K.Cell) (i : ZMod 2) : down K (up K F i) = F :=
  Subtype.ext (project_liftAt K F i)

theorem dim_down (X : K.colourCover.Cell) :
    K.colourCover.dimension X.val = K.dimension (down K X).val := rfl

theorem down_mono : Monotone (down K) := fun _ _ h => project_mono h

theorem le_iff_of_mem {X Y : K.colourCover.Cell} {z : Sheet V}
    (hx : z ∈ X.val) (hy : z ∈ Y.val) : X ≤ Y ↔ down K X ≤ down K Y :=
  ⟨fun h => down_mono K h, fun h => (isLift_cell K X).subset (isLift_cell K Y) hx hy h⟩

theorem lift_vertex (F : K.Cell) {z : Sheet V} (hz : z.1 ∈ F.val) :
    ∃ i, z ∈ (up K F i).val :=
  ⟨z.2 - K.localParity F ⟨z.1, hz⟩, (mem_liftAt K F _ _).mpr ⟨hz, by abel⟩⟩

theorem lift_unique (F : K.Cell) {z : Sheet V} {i j : ZMod 2}
    (hi : z ∈ (up K F i).val) (hj : z ∈ (up K F j).val) : i = j := by
  obtain ⟨_, ei⟩ := (mem_liftAt K F i z).mp hi
  obtain ⟨_, ej⟩ := (mem_liftAt K F j z).mp hj
  exact add_left_cancel (ei.symm.trans ej)

theorem exists_up (X : K.colourCover.Cell) : ∃ i, up K (down K X) i = X := by
  obtain ⟨z, hz⟩ := (isLift_cell K X).nonempty
  obtain ⟨i, hi⟩ := lift_vertex K (down K X) (mem_project_of_mem hz)
  exact ⟨i, le_antisymm ((le_iff_of_mem K hi hz).mpr (down_up K _ _).le)
    ((le_iff_of_mem K hz hi).mpr (down_up K _ _).symm.le)⟩

theorem up_injective (F : K.Cell) : Function.Injective (up K F) := by
  intro i j e
  obtain ⟨z, hz⟩ := (isLift_cell K (up K F i)).nonempty
  exact lift_unique K F hz (e ▸ hz)

theorem exists_above (X : K.colourCover.Cell) (F : K.Cell) (h : down K X ≤ F) :
    ∃ Y : K.colourCover.Cell, down K Y = F ∧ X ≤ Y := by
  obtain ⟨z, hz⟩ := (isLift_cell K X).nonempty
  obtain ⟨i, hi⟩ := lift_vertex K F (z := z) (h (mem_project_of_mem hz))
  exact ⟨up K F i, down_up K F i, (le_iff_of_mem K hz hi).mpr (by rwa [down_up])⟩

theorem exists_below (X : K.colourCover.Cell) (F : K.Cell) (h : F ≤ down K X) :
    ∃ Y : K.colourCover.Cell, down K Y = F ∧ Y ≤ X := by
  obtain ⟨v, hv⟩ := K.nonempty F.val F.property
  obtain ⟨z, hz, he⟩ := mem_project.mp (h hv)
  obtain ⟨i, hi⟩ := lift_vertex K F (z := z) (he.symm ▸ hv)
  exact ⟨up K F i, down_up K F i, (le_iff_of_mem K hi hz).mpr (by rwa [down_up])⟩

/-- Count actual cells in every dimension, with no purity assumption. -/
def faceEquiv (i : ℕ) : K.Facet i × ZMod 2 ≃ K.colourCover.Facet i :=
  Equiv.ofBijective
    (fun x => ⟨up K x.1.val x.2, by rw [dim_down, down_up]; exact x.1.property⟩)
    ⟨by
      rintro ⟨F, s⟩ ⟨G, t⟩ h
      have e : up K F.val s = up K G.val t := congrArg Subtype.val h
      have hFG : F = G := Subtype.ext (by simpa only [down_up] using congrArg (down K) e)
      subst G
      exact Prod.ext rfl (up_injective K F.val e),
    by
      intro X
      obtain ⟨s, hs⟩ := exists_up K X.val
      exact ⟨(⟨down K X.val, X.property⟩, s), Subtype.ext hs⟩⟩

theorem faceNumber (i : ℕ) : K.colourCover.faceNumber i = 2 * K.faceNumber i := by
  change Fintype.card (K.colourCover.Facet i) = 2 * Fintype.card (K.Facet i)
  rw [← Fintype.card_congr (faceEquiv K i), Fintype.card_prod, ZMod.card, Nat.mul_comm]

theorem down_strictMono : StrictMono (down K) := by
  intro X Y h
  refine lt_of_le_of_ne (down_mono K h.le) ?_
  intro e
  apply h.ne
  apply (K.colourCover.dimension_eq_iff_eq X Y h.le).mp
  rw [dim_down, dim_down, e]

/-- At each lift the entire link, represented by its strict cofaces, is unchanged. -/
def cofaceOrderIso (R : K.colourCover.Cell) :
    K.colourCover.Cofaces R ≃o K.Cofaces (down K R) := by
  let f : K.colourCover.Cofaces R → K.Cofaces (down K R) :=
    fun X => ⟨down K X.val, down_strictMono K X.property⟩
  have hreflect (X Y : K.colourCover.Cofaces R) : f X ≤ f Y ↔ X ≤ Y := by
    obtain ⟨z, hz⟩ := (isLift_cell K R).nonempty
    exact (le_iff_of_mem K (X.property.le hz) (Y.property.le hz)).symm
  have hinj : Function.Injective f := by
    intro X Y e
    exact le_antisymm ((hreflect _ _).mp e.le) ((hreflect _ _).mp e.symm.le)
  have hsurj : Function.Surjective f := by
    intro S
    obtain ⟨X, he, hRX⟩ := exists_above K R S.val S.property.le
    have hlt : R < X := lt_of_le_of_ne hRX (fun e => S.property.ne
      ((congrArg (down K) e).trans he))
    exact ⟨⟨X, hlt⟩, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hreflect _ _⟩

end ColourCover

open ColourCover

variable {K} {k : Type*} [Field k] {m : ℕ}

/-- The cover is a closed homology manifold over the same field, whether
it is connected or disconnected. -/
theorem IsClosedHomologyManifold.colourCover (h : K.IsClosedHomologyManifold k m) :
    K.colourCover.IsClosedHomologyManifold k m := by
  refine ⟨fun R => ?_, fun R hr => ?_⟩
  · obtain ⟨F, hF⟩ := h.pure (down K R)
    obtain ⟨Y, he, hRY⟩ := exists_above K R F.val hF
    exact ⟨⟨Y, by rw [dim_down, he]; exact F.property⟩, hRY⟩
  · exact (h.link (down K R) hr).of_orderIso (cofaceOrderIso K R)

end Cubical.PL.CubeComplex

end

end Papers.arxiv_2612_40165
