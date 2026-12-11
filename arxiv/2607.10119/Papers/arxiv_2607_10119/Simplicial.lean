/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Probability.PMF
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped ENNReal BigOperators

variable {V C : Type*} {G : SimpleGraph V}

/-- The vertices retained after deleting `v`. -/
abbrev retainedVertices (v : V) : Set V := {u | u ≠ v}

/-- Restrict a coloring to the induced graph with one vertex deleted. -/
def deleteVertexColoring (v : V) (σ : G.Coloring C) :
    (G.induce (retainedVertices v)).Coloring C :=
  SimpleGraph.Coloring.mk (fun u => σ u.val) (fun hadj => σ.valid hadj)

/-- Restricting the coloring preserves the color at every retained vertex. -/
theorem deleteVertexColoring_apply (v : V) (σ : G.Coloring C) (u : retainedVertices v) :
    deleteVertexColoring v σ u = σ u.val := by
  unfold deleteVertexColoring
  rfl

private theorem neighbor_ne_vertex (v : V) (u : G.neighborSet v) : u.val ≠ v := by
  intro h
  exact G.ne_of_adj u.property h.symm

/-- The colors already assigned to the neighbors of the deleted vertex. -/
def usedNeighborColors (v : V) (τ : (G.induce (retainedVertices v)).Coloring C) : Set C :=
  Set.range (fun u : G.neighborSet v => τ ⟨u.val, neighbor_ne_vertex v u⟩)

theorem mem_usedNeighborColors_iff {v : V}
    {τ : (G.induce (retainedVertices v)).Coloring C} {c : C} :
    c ∈ usedNeighborColors v τ ↔ ∃ u : retainedVertices v, G.Adj v u.val ∧ τ u = c := by
  rw [usedNeighborColors]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨⟨u.val, neighbor_ne_vertex v u⟩, u.property, hu⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨⟨u.val, hu⟩, hc⟩

/-- The colors with which the deleted vertex can be put back. -/
abbrev AvailableColors (v : V) (τ : (G.induce (retainedVertices v)).Coloring C) :=
  (usedNeighborColors v τ)ᶜ

open Classical in
/-- Extend a proper coloring by choosing an available color for the deleted vertex. -/
noncomputable def extendVertexColoring (v : V) (τ : (G.induce (retainedVertices v)).Coloring C)
    (a : AvailableColors v τ) : G.Coloring C := by
  let newColor (u : V) := if hu : u = v then a.val else τ ⟨u, hu⟩
  refine SimpleGraph.Coloring.mk newColor ?_
  intro u w huw
  by_cases hu : u = v <;> by_cases hw : w = v
  · exact False.elim (G.ne_of_adj huw (hu.trans hw.symm))
  · rw [show newColor u = a.val from dite_eq_left hu,
        show newColor w = τ ⟨w, hw⟩ from dite_eq_right hw]
    intro he
    have ha : a.val ∉ usedNeighborColors v τ := a.property
    apply ha
    have h' : G.Adj v w := hu ▸ huw
    exact ⟨⟨w, h'⟩, he.symm⟩
  · rw [show newColor u = τ ⟨u, hu⟩ from dite_eq_right hu,
        show newColor w = a.val from dite_eq_left hw]
    intro he
    have ha : a.val ∉ usedNeighborColors v τ := a.property
    apply ha
    have h' : G.Adj v u := hw ▸ huw.symm
    exact ⟨⟨u, h'⟩, he⟩
  · rw [show newColor u = τ ⟨u, hu⟩ from dite_eq_right hu,
        show newColor w = τ ⟨w, hw⟩ from dite_eq_right hw]
    exact τ.valid huw

@[simp] theorem extendVertexColoring_self (v : V)
    (τ : (G.induce (retainedVertices v)).Coloring C) (a : AvailableColors v τ) :
    extendVertexColoring v τ a v = a.val := by
  classical simp [extendVertexColoring, SimpleGraph.Coloring.mk]

@[simp] theorem extendVertexColoring_of_ne (v : V)
    (τ : (G.induce (retainedVertices v)).Coloring C) (a : AvailableColors v τ)
    (u : V) (hu : u ≠ v) :
    extendVertexColoring v τ a u = τ ⟨u, hu⟩ := by
  classical simp [extendVertexColoring, SimpleGraph.Coloring.mk, hu]

/-- Extending a coloring of the smaller graph is exactly choosing an available color. -/
noncomputable def deleteVertexColoringFiberEquiv (v : V)
    (τ : (G.induce (retainedVertices v)).Coloring C) :
    {σ // deleteVertexColoring v σ = τ} ≃ AvailableColors v τ where
  toFun σ := ⟨σ.val v, by
    intro he
    obtain ⟨u, hu⟩ := he
    have h := congrArg (fun η : (G.induce (retainedVertices v)).Coloring C =>
      η ⟨u.val, neighbor_ne_vertex v u⟩) σ.property
    exact σ.val.valid (show G.Adj v u.val from u.property).symm (h.trans hu)⟩
  invFun a := ⟨extendVertexColoring v τ a, by
    apply RelHom.ext
    intro u
    change extendVertexColoring v τ a u.val = τ u
    exact extendVertexColoring_of_ne v τ a u.val u.property⟩
  left_inv σ := by
    apply Subtype.ext
    apply RelHom.ext
    intro u
    by_cases hu : u = v
    · subst u
      exact extendVertexColoring_self v τ _
    · rw [extendVertexColoring_of_ne v τ _ u hu]
      exact (congrArg (fun η => η ⟨u, hu⟩) σ.property).symm
  right_inv a := Subtype.ext (extendVertexColoring_self v τ a)

theorem deleteVertexColoringFiberEquiv_apply (v : V)
    (τ : (G.induce (retainedVertices v)).Coloring C)
    (σ : {σ // deleteVertexColoring v σ = τ}) :
    (deleteVertexColoringFiberEquiv v τ σ).val = σ.val v := by
  rw [deleteVertexColoringFiberEquiv]
  rfl

theorem natCard_availableColors [Finite V] [Fintype C] (v : V) (hv : G.IsSimplicial v)
    (τ : (G.induce (retainedVertices v)).Coloring C) :
    Nat.card (AvailableColors v τ) = Fintype.card C - Nat.card (G.neighborSet v) := by
  classical
  let f (u : G.neighborSet v) := τ ⟨u.val, neighbor_ne_vertex v u⟩
  have hf : Function.Injective f := by
    intro u w he
    by_contra hne
    have hvals : u.val ≠ w.val := fun h => hne (Subtype.ext h)
    exact τ.valid (v := ⟨u.val, neighbor_ne_vertex v u⟩)
      (w := ⟨w.val, neighbor_ne_vertex v w⟩) (hv u.property w.property hvals) he
  let s := usedNeighborColors v τ
  let neighbors : Fintype (G.neighborSet v) := Fintype.ofFinite _
  let used : Fintype s := Fintype.ofFinite _
  let : Fintype (↥sᶜ : Type _) := Fintype.ofFinite _
  have hcard : @Fintype.card s used = @Fintype.card (G.neighborSet v) neighbors :=
    (@Fintype.card_congr (G.neighborSet v) s neighbors used (Equiv.ofInjective f hf)).symm
  change Nat.card (↥sᶜ : Type _) = _
  rw [Nat.card_eq_fintype_card (α := (↥sᶜ : Type _)),
    @Nat.card_eq_fintype_card (G.neighborSet v) neighbors,
    @Fintype.card_compl_set C _ s used _, hcard]

/-- Each coloring after deletion of a simplicial vertex has the same number of extensions. -/
theorem natCard_deleteVertexColoringFiber [Finite V] [Fintype C] (v : V) (hv : G.IsSimplicial v)
    (τ : (G.induce (retainedVertices v)).Coloring C) :
    Nat.card {σ // deleteVertexColoring v σ = τ} =
      Fintype.card C - Nat.card (G.neighborSet v) :=
  (Nat.card_congr (deleteVertexColoringFiberEquiv v τ)).trans (natCard_availableColors v hv τ)

open Classical in
/-- The uniform proper-coloring measure projects to the uniform measure after deleting a
simplicial vertex. -/
theorem uniformOfFintype_map_deleteVertexColoring [Fintype V] [Fintype C]
    [Nonempty (G.Coloring C)] (v : V) (hv : G.IsSimplicial v) :
    let _ : Nonempty ((G.induce (retainedVertices v)).Coloring C) :=
      Nonempty.map (deleteVertexColoring v) inferInstance
    (uniformOfFintype (G.Coloring C)).map (deleteVertexColoring v) =
      uniformOfFintype ((G.induce (retainedVertices v)).Coloring C) := by
  classical
  let Ω := (G.induce (retainedVertices v)).Coloring C
  let : Nonempty Ω := Nonempty.map (deleteVertexColoring v) inferInstance
  let P : PMF Ω := (uniformOfFintype (G.Coloring C)).map (deleteVertexColoring v)
  change P = uniformOfFintype Ω
  have hmass (x y : Ω) : P x = P y := by
    simp only [P, uniformOfFintype_map_apply, natCard_deleteVertexColoringFiber v hv]
  have hsum : ∑ x : Ω, P x = 1 := by simpa only [tsum_fintype] using P.tsum_coe
  ext x
  have hs : (Fintype.card Ω : ℝ≥0∞) * P x = 1 := by
    simpa only [hmass _ x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  have hn : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformOfFintype_apply]
  calc
    P x = (Fintype.card Ω : ℝ≥0∞)⁻¹ * ((Fintype.card Ω : ℝ≥0∞) * P x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
    _ = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by rw [hs, mul_one]

end

end Papers.arxiv_2607_10119
