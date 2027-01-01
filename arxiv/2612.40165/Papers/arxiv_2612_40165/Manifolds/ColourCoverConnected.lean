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

public import Papers.arxiv_2612_40165.Manifolds.ColourCoverLinks

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Connectivity of the colouring cover

Every path of comparable cells lifts once its initial lift is chosen. If
the cover is disconnected, each component consequently contains exactly one
lift of each cell. The colours on its lifted vertices then give a proper
colouring downstairs. This proves connectivity in the non-bipartite case
without any assumption on the first homology group.
-/

noncomputable section

namespace Cubical.PL.CubeComplex.ColourCover

open Cubical.PL.OrderCohomology

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

/-- Identify the two residues modulo two with the two Boolean colours. -/
def asBool : ZMod 2 ≃ Bool :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_bool])

theorem colors_ne (F : K.colourCover.Cell) {x y : Sheet V} (hx : x ∈ F.val)
    (hy : y ∈ F.val) (h : K.graph.Adj x.1 y.1) : asBool x.2 ≠ asBool y.2 := by
  have hp := (isLift_cell K F).2 (down K F) x hx y hy
    (mem_project_of_mem hx) (mem_project_of_mem hy)
  rw [K.localParity_adj _ _ _ h] at hp
  intro e
  rw [asBool.injective e, CharTwo.add_self_eq_zero] at hp
  exact zero_ne_one hp

/-- The second coordinate properly colours the graph upstairs. -/
def coloring : K.colourCover.graph.Coloring Bool := by
  refine SimpleGraph.Coloring.mk (fun x => asBool x.2) (fun {x y} h => ?_)
  let F : K.colourCover.Cell := ⟨{x, y}, h.2.1⟩
  have hx : x ∈ F.val := by simp [F]
  have hy : y ∈ F.val := by simp [F]
  have he : (down K F).val = {x.1, y.1} := by simp [down, project, F]
  apply colors_ne K F hx hy
  exact ⟨fun e => h.1 ((isLift_cell K F).unique hx hy e), he ▸ (down K F).property,
    he ▸ (show K.dimension (down K F).val = 1 from h.2.2)⟩

private theorem comparable_reachable {P : Type*} [PartialOrder P] {x y : P}
    (h : x ≤ y) : (comparableGraph P).Reachable x y := by
  rcases h.eq_or_lt with rfl | h
  · exact .refl _
  · exact SimpleGraph.Adj.reachable (G := comparableGraph P) (Or.inl h)

/-- Paths in the order complex lift through the prescribed initial cell. -/
theorem reachable_lift (hc : (comparableGraph K.Cell).Connected)
    (X : K.colourCover.Cell) (S : K.Cell) :
    ∃ Y : K.colourCover.Cell, down K Y = S ∧
      (comparableGraph K.colourCover.Cell).Reachable X Y := by
  suffices ∀ A B : K.Cell, (comparableGraph K.Cell).Walk A B →
      ∀ Z : K.colourCover.Cell, down K Z = A →
        ∃ Y : K.colourCover.Cell, down K Y = B ∧
          (comparableGraph K.colourCover.Cell).Reachable Z Y by
    obtain ⟨w⟩ := hc (down K X) S
    exact this _ _ w X rfl
  intro A B w
  induction w with
  | nil => exact fun Z hz => ⟨Z, hz, .refl _⟩
  | @cons F G H e w ih =>
    intro Z hz
    obtain ⟨W, hw, hr⟩ : ∃ W : K.colourCover.Cell, down K W = G ∧
        (comparableGraph K.colourCover.Cell).Reachable Z W := by
      rcases e with h | h
      · obtain ⟨W, he, hZW⟩ := exists_above K Z G (hz.le.trans h.le)
        exact ⟨W, he, comparable_reachable hZW⟩
      · obtain ⟨W, he, hWZ⟩ := exists_below K Z G (h.le.trans hz.symm.le)
        exact ⟨W, he, (comparable_reachable hWZ).symm⟩
    obtain ⟨Y, he, hWY⟩ := ih W hw
    exact ⟨Y, he, hr.trans hWY⟩

private theorem two_sheets {i j : ZMod 2} (h : i ≠ j) (t : ZMod 2) : t = i ∨ t = j := by
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    first | exact (h rfl).elim | exact Or.inl rfl | exact Or.inr rfl

/-- In a disconnected double cover a component cannot meet both sheets
of any one cell, since every cell lifts to that component. -/
theorem unique_in_component (hc : (comparableGraph K.Cell).Connected)
    (hd : ¬ (comparableGraph K.colourCover.Cell).Connected)
    {X Y : K.colourCover.Cell} (he : down K X = down K Y)
    (h : (comparableGraph K.colourCover.Cell).Reachable X Y) : X = Y := by
  by_contra hn
  obtain ⟨i, hi⟩ := exists_up K X
  obtain ⟨j, hj⟩ := exists_up K Y
  rw [← he] at hj
  have hij : i ≠ j := fun e => hn (hi.symm.trans ((congrArg (up K (down K X)) e).trans hj))
  apply hd
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨X, fun Z => ?_⟩
  obtain ⟨T, ht, hZT⟩ := reachable_lift K hc Z (down K X)
  obtain ⟨t, hT⟩ := exists_up K T
  rw [ht] at hT
  rcases two_sheets hij t with rfl | rfl
  · have hTX : T = X := hT.symm.trans hi
    exact hTX ▸ hZT.symm
  · have hTY : T = Y := hT.symm.trans hj
    exact h.trans (hTY ▸ hZT.symm)

@[simp] theorem down_vertex (x : Sheet V) :
    down K (K.colourCover.vertexCell x) = K.vertexCell x.1 := by
  apply Subtype.ext
  simp [down, project, vertexCell]

/-- A disconnected colouring cover supplies a colouring of the original graph. -/
theorem coloring_of_disconnected (hc : (comparableGraph K.Cell).Connected)
    (hd : ¬ (comparableGraph K.colourCover.Cell).Connected) :
    Nonempty (K.graph.Coloring Bool) := by
  obtain ⟨F⟩ := hc.nonempty
  let X := up K F 0
  let G := comparableGraph K.colourCover.Cell
  have lifts (v : V) : ∃ x : Sheet V, x.1 = v ∧ G.Reachable X (K.colourCover.vertexCell x) := by
    obtain ⟨Y, he, hr⟩ := reachable_lift K hc X (K.vertexCell v)
    obtain ⟨x, hx⟩ := (isLift_cell K Y).nonempty
    have hp : x.1 ∈ (down K Y).val := mem_project_of_mem hx
    rw [he, K.mem_vertexCell] at hp
    exact ⟨x, hp, hr.trans
      (comparable_reachable ((K.colourCover.vertexCell_le_iff _ _).mpr hx)).symm⟩
  choose x hx hr using lifts
  refine ⟨SimpleGraph.Coloring.mk (fun v => asBool (x v).2) (fun {v w} h => ?_)⟩
  let E : K.Cell := ⟨{v, w}, h.2.1⟩
  have hv : down K (K.colourCover.vertexCell (x v)) ≤ E := by
    rw [down_vertex, hx, K.vertexCell_le_iff]
    simp [E]
  obtain ⟨Y, he, hY⟩ := exists_above K _ E hv
  have hw : w ∈ (down K Y).val := by rw [he]; simp [E]
  obtain ⟨y, hy, ey⟩ := mem_project.mp hw
  have hreach : G.Reachable X (K.colourCover.vertexCell y) :=
    ((hr v).trans (comparable_reachable hY)).trans
      (comparable_reachable ((K.colourCover.vertexCell_le_iff _ _).mpr hy)).symm
  have e : K.colourCover.vertexCell y = K.colourCover.vertexCell (x w) :=
    unique_in_component K hc hd (by rw [down_vertex, down_vertex, ey, hx])
      (hreach.symm.trans (hr w))
  have hxy : x w ∈ Y.val :=
    (K.colourCover.vertexCell_le_iff _ _).mp (e ▸ (K.colourCover.vertexCell_le_iff _ _).mpr hy)
  exact colors_ne K Y ((K.colourCover.vertexCell_le_iff _ _).mp hY) hxy
    (by rw [hx, hx]; exact h)

theorem connected (hc : (comparableGraph K.Cell).Connected)
    (hn : ¬ Nonempty (K.graph.Coloring Bool)) : (comparableGraph K.colourCover.Cell).Connected := by
  by_contra hd
  exact hn (coloring_of_disconnected K hc hd)

end Cubical.PL.CubeComplex.ColourCover

end

end Papers.arxiv_2612_40165
