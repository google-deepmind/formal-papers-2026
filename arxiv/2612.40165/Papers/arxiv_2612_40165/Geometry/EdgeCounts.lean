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

public import Papers.arxiv_2612_40165.Geometry.VertexSliceCounts
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace Papers.arxiv_2612_40165

/-! # The geometric one-face count is the ordinary graph edge count -/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ}

theorem edge_vertices_card (P : ConvexPolytope n)
    {F : Set (E n)} (hF : P.IsFace F) (hdF : faceDim F = 1) :
    (facePolytope P hF).vertices.card = 2 := by
  obtain ⟨v, hv⟩ := (facePolytope P hF).vertices_nonempty
  have hvP := (Finset.mem_filter.mp hv).1
  have hvF := (Finset.mem_filter.mp hv).2
  obtain ⟨w, hwP, hwF, hwv, hseg⟩ := spigolo_segmento P hF hdF hvP hvF
  have hvertices : (facePolytope P hF).vertices = {v, w} := by
    ext z
    simp only [facePolytope, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzP, hzF⟩
      exact vertice_in_segmento_estremo_generico P hF hseg hzP hzF
    · rintro (rfl | rfl)
      · exact ⟨hvP, hvF⟩
      · exact ⟨hwP, hwF⟩
  rw [hvertices]
  simp [hwv.symm]

theorem incidentFaceNumber_one_eq_degree (P : ConvexPolytope n)
    (hdim : 1 ≤ P.dim) (v : VertexType P) :
    incidentFaceNumber P v 1 = (polytopeGraph P).degree v := by
  let D : DatiFetta P v.val := Classical.choice (esiste_datiFetta P v.property hdim)
  calc
    incidentFaceNumber P v 1 = faceNumber D.politopo 0 :=
      (D.faceNumber_eq_incidentFaceNumber 0).symm
    _ = D.politopo.vertices.card := faceNumber_zero D.politopo
    _ = (polytopeGraph P).degree v := D.vertices_card_eq_degree

theorem sum_degrees_eq_two_faceNumber (P : ConvexPolytope n) (hdim : 1 ≤ P.dim) :
    ∑ v : VertexType P, (polytopeGraph P).degree v = faceNumber P 1 * 2 := by
  calc
    _ = ∑ v : VertexType P, incidentFaceNumber P v 1 := by
      apply Finset.sum_congr rfl
      intro v _
      exact (incidentFaceNumber_one_eq_degree P hdim v).symm
    _ = faceNumber P 1 * 2 :=
      sum_incidentFaceNumber_of_uniform_vertices P 1 2
        (fun F => edge_vertices_card P F.val.property F.property)

/-- In positive dimension, graph edges and exposed one-faces have the same count. -/
theorem edgeSet_card_eq_faceNumber (P : ConvexPolytope n) (hdim : 1 ≤ P.dim) :
    Fintype.card (polytopeGraph P).edgeSet = faceNumber P 1 := by
  have h := (polytopeGraph P).sum_degrees_eq_twice_card_edges
  rw [sum_degrees_eq_two_faceNumber P hdim] at h
  rw [SimpleGraph.card_edgeSet]
  omega

end PolytopeGeometry

end Papers.arxiv_2612_40165
