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
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Manifolds.CubeComplex
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2612_40165.Rigidity.ColoredGraph
public import Papers.arxiv_2612_40165.Rigidity.FacetDetermination

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A facet cover connected along ridges
-/

noncomputable section

namespace Cubical.PL.CubeComplex

open Cubical.Bipartite
attribute [local instance low] Classical.propDecidable

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)
/-- Cells of the specified top dimension. -/
abbrev Facet (m : ℕ) := {F : K.Cell // K.dimension F.val = m}

/-- Two facets share a codimension-one subcell. -/
def facetStep (m : ℕ) (F G : K.Facet m) : Prop :=
  ∃ R : K.Cell, R ≤ F.val ∧ R ≤ G.val ∧ K.dimension R.val + 1 = m

theorem cell_neighbor (F : K.Cell) (hd : 1 ≤ K.dimension F.val)
    (v : V) (hv : v ∈ F.val) : ∃ w, w ∈ F.val ∧ K.graph.Adj v w := by
  let s := (K.cellVertex F).symm ⟨v, hv⟩
  let i : Fin (K.dimension F.val) := ⟨0, by omega⟩
  let w := K.cellVertex F (Cube.flip s i)
  refine ⟨w.val, w.property, ?_⟩
  have h := (K.chart_adj_iff F s (Cube.flip s i)).mpr ⟨i, rfl⟩
  simpa only [s, Equiv.apply_symm_apply] using h

/-- Cube matching across a codimension-one cell, transported through
the actual cell chart. -/
theorem cell_ridge_matching (F R : K.Cell) (hRF : R ≤ F)
    (hd : K.dimension R.val + 1 = K.dimension F.val)
    (v : V) (hvF : v ∈ F.val) (hvR : v ∉ R.val) :
    ∃ w, w ∈ R.val ∧ K.graph.Adj v w := by
  obtain ⟨s, A, hA⟩ := K.subfaces F.val F.property R.val R.property hRF
  change R.val = chartFace (K.cellVertex F) s A at hA
  have hcard : A.card + 1 = K.dimension F.val := by
    rw [hA, K.chart_face_dimension] at hd
    exact hd
  let x := (K.cellVertex F).symm ⟨v, hvF⟩
  have hx : x ∉ Cube.FaceAt s A := by
    intro hx
    apply hvR
    rw [hA]
    exact (mem_chartFace (K.cellVertex F) s A ⟨v, hvF⟩).mpr
      ((mem_coordinateFace s x A).mpr hx)
  obtain ⟨y, hy, hxy⟩ := Cube.ridge_matching s x A hcard hx
  refine ⟨(K.cellVertex F y).val, ?_, ?_⟩
  · rw [hA]
    apply (mem_chartFace (K.cellVertex F) s A (K.cellVertex F y)).mpr
    simpa only [Equiv.symm_apply_apply, mem_coordinateFace] using hy
  · have h := (K.chart_adj_iff F x y).mpr hxy
    simpa only [x, Equiv.apply_symm_apply] using h

theorem facet_crossing {m : ℕ} (F G : K.Facet m)
    (hFG : K.facetStep m F G) (v : V) (hvG : v ∈ G.val.val) (hvF : v ∉ F.val.val) :
    ∃ w, w ∈ F.val.val ∧ K.graph.Adj v w := by
  obtain ⟨R, hRF, hRG, hdR⟩ := hFG
  obtain ⟨w, hw, hvw⟩ := K.cell_ridge_matching G.val R hRG
    (hdR.trans G.property.symm) v hvG (fun h => hvF (hRF h))
  exact ⟨w, hRF hw, hvw⟩

/-- Incidence data needed to propagate across the top-dimensional cubes. -/
structure ConnectedFacetCover (m : ℕ) : Prop where
  /-- Every vertex lies in a facet. -/
  vertex_in_facet : ∀ v : V, ∃ F : K.Facet m, v ∈ F.val.val
  /-- Facets can be joined through a chain of ridges. -/
  connected : ∀ F G : K.Facet m, Relation.ReflTransGen (K.facetStep m) F G
/-- The incidence structure for the bipartite rigidity argument. -/
def facetCoverOfConnected {m : ℕ} (hK : K.ConnectedFacetCover m) (hm : 1 ≤ m)
    (c : K.graph.Coloring Bool) : Cubical.FacetCover (black c) (white c) (K.Facet m) where
  blackVertices F := {b | b.val ∈ F.val.val}
  whiteVertices F := {w | w.val ∈ F.val.val}
  edges F := {e | e.val.1.val ∈ F.val.val ∧ e.val.2.val ∈ F.val.val}
  edgeBlack _ _ h := h.1
  edgeWhite _ _ h := h.2
  coverBlack b := hK.vertex_in_facet b.val
  coverWhite w := hK.vertex_in_facet w.val
  whiteIncident F w hw := by
    obtain ⟨b, hbF, hwb⟩ := K.cell_neighbor F.val (by rw [F.property]; exact hm) w.val hw
    let b' : Black c := ⟨b, color_black_of_adj_white c w hwb⟩
    exact ⟨⟨(b', w), hwb.symm⟩, ⟨hbF, hw⟩, rfl⟩
  neighbors F := {G | K.facetStep m F G}
  connected := hK.connected
  crossing F G hFG b hb := by
    by_cases hbF : b.val ∈ F.val.val
    · exact Or.inl hbF
    · obtain ⟨w, hwF, hbw⟩ := K.facet_crossing F G hFG b.val hb hbF
      let w' : White c := ⟨w, color_white_of_adj_black c b hbw⟩
      exact Or.inr ⟨⟨(b, w'), hbw⟩, rfl, hwF⟩
end Cubical.PL.CubeComplex

end
end Papers.arxiv_2612_40165
