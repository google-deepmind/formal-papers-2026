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

public import Papers.arxiv_2612_40165.ConeSeven.PolarComparison
public import Papers.arxiv_2612_40165.Geometry.VertexSliceSimplicial

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Hetyei's formula for geometric vertex figures

For each positive-dimensional proper face its number of incidences with
vertices is `2^k`. Thus the short cubical transform is the sum of the
simplicial transforms of the actual hyperplane sections at vertices.
-/

open Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n d : ℕ} {P : ConvexPolytope n}

/-- Hetyei's identity with an arbitrary choice of separating slice at every
vertex. The index ranges through the entire short vector. -/
theorem IsCubical.hetyei (hc : IsCubical P) (hd : P.dim = d) (hd2 : 2 ≤ d)
    (D : ∀ v : VertexType P, DatiFetta P v.val) {i : ℕ} (hi : i < d) :
    ∑ v, simplexH (d - 1) (realFaces (D v).politopo) i = shortH d (realFaces P) i := by
  refine sum_simplexH (realFaces P) (fun v => realFaces (D v).politopo) ?_ i ?_
  · simp [realFaces, faceNumber_zero, VertexType]
  intro k hk hki
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have he := sum_vertexFigure_faceNumber_of_uniform_vertices D j (2 ^ (j + 1)) (by
    intro F
    rw [hc.face_vertices_card P (by omega) F.val.property (by
      have := F.property
      omega), F.property])
  unfold realFaces
  simp only [Nat.succ_sub_one]
  rw [mul_comm]
  exact_mod_cast he

/-- Equation for two consecutive long differences, valid for every
`1 ≤ j < d`, with `j = i + 1`. -/
theorem IsCubical.link_g (hc : IsCubical P) (hd : P.dim = d) (hd2 : 2 ≤ d)
    (D : ∀ v : VertexType P, DatiFetta P v.val) {i : ℕ} (hi : i + 1 < d) :
    ∑ v, (simplexH (d - 1) (realFaces (D v).politopo) (i + 1) -
      simplexH (d - 1) (realFaces (D v).politopo) i) =
      longG d (realFaces P) (i + 1) + longG d (realFaces P) (i + 2) := by
  rw [Finset.sum_sub_distrib, hc.hetyei hd hd2 D hi, hc.hetyei hd hd2 D (by omega),
    consecutive_short]

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
