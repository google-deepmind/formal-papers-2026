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

public import Papers.arxiv_2612_40165.Equality.FirstNeighborhood
public import Papers.arxiv_2612_40165.Cube.Subfaces
public import Papers.arxiv_2612_40165.Geometry.FacetCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Incidences at one colour

A positive-dimensional proper face is a cube whose vertices split
equally between the two colours. Indexing the incidences in both
orders gives the one-colour analogue of the vertex-figure count.
-/

open Set Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

variable {n : ℕ} {P : ConvexPolytope n} (c : (polytopeGraph P).Coloring Bool)

/-- Reindex white vertex–face incidences first by vertex, then by face. -/
def whiteIncidenceEquiv (i : ℕ) :
    (Σ w : White c, IncidentFaceType P w.val i) ≃
      (Σ F : DimFaceType P i, {w : White c // w.val.val ∈ F.val.val}) where
  toFun p := ⟨⟨p.2.val, p.2.property.1⟩, ⟨p.1, p.2.property.2⟩⟩
  invFun p := ⟨p.2.val, ⟨p.1.val, p.1.property, p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem IsCubical.white_face_card (hc : IsCubical P) (i : ℕ) (hi : i + 1 < P.dim)
    (F : DimFaceType P (i + 1)) :
    Fintype.card {w : White c // w.val.val ∈ F.val.val} = 2 ^ i := by
  obtain ⟨e⟩ := hc.properFace_isCube P (by omega) F.val.property
    (by rw [F.property]; exact hi)
  rw [F.property] at e
  exact (Fintype.card_congr (faceWhiteEquiv P c F.val.property)).trans
    (cube_equivalence_color_cards _ i e (faceColoring P c F.val.property)).2

variable {c}

theorem IsCubical.white_figure_count (hc : IsCubical P)
    (D : (w : White c) → DatiFetta P w.val.val) (i : ℕ) (hi : i + 1 < P.dim) :
    ∑ w, faceNumber (D w).politopo i = faceNumber P (i + 1) * 2 ^ i := by
  have he := Fintype.card_congr (whiteIncidenceEquiv c (i + 1))
  simp only [Fintype.card_sigma, hc.white_face_card c i hi, sum_const, card_univ,
    smul_eq_mul, card_dimFaceType] at he
  simp_rw [DatiFetta.faceNumber_eq_incidentFaceNumber]
  exact he

theorem IsCubical.white_degree_count (hc : IsCubical P)
    (D : (w : White c) → DatiFetta P w.val.val) (hd : 2 ≤ P.dim) :
    ∑ w, (D w).politopo.vertices.card = faceNumber P 1 := by
  simpa only [faceNumber_zero, pow_zero, mul_one] using hc.white_figure_count D 0 (by omega)

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
