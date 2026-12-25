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

public import Papers.arxiv_2612_40165.Geometry.SquareStars
public import Papers.arxiv_2612_40165.Geometry.VertexSliceSimplicial
public import Papers.arxiv_2612_40165.Geometry.SimplicialRigidity

@[expose] public section

namespace Papers.arxiv_2612_40165

/-! # Generic rigidity of the actual vertex links of cubical polytopes -/

attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ}

theorem IsCubical.neighborLink_genericallyRigid (P : ConvexPolytope n)
    (hc : IsCubical P) (hdim : 4 ≤ P.dim) (v : VertexType P) :
    Cubical.Rigidity.GenericallyRigid (neighborLinkGraph v)
      (EuclideanSpace ℝ (Fin (P.dim - 1))) := by
  have hd1 : 1 ≤ P.dim := by omega
  let D : DatiFetta P v.val := Classical.choice (esiste_datiFetta P v.property hd1)
  have hd := D.politopo_dim_add_one (by omega)
  have hdimD : D.politopo.dim = P.dim - 1 := by omega
  have hs := D.isSimplicial_of_cubical hc (by omega)
  have hrigid := hs.genericallyRigid (H := EuclideanSpace ℝ (Fin (P.dim - 1)))
    D.politopo (by omega) (by simp [hdimD])
  exact hrigid.of_iso D.neighborGraphIso.symm

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
