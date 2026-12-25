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

public import Papers.arxiv_2612_40165.Equality.BoundaryHull
public import Papers.arxiv_2612_40165.Equality.NoMissing
public import Papers.arxiv_2612_40165.ConeSeven.VertexMinimum

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A full cube boundary determines the face lattice

The labels exhaust the vertices and the sides exhaust the facets.
Vertex–facet incidence therefore recovers the full order isomorphism.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n}

namespace CubeFrame

variable {B : CubeFrame n k}

/-- Identify a set of indices with its Boolean characteristic function. -/
def bitEquiv (k : ℕ) : Label k ≃ Cubical.Cube.Vertex k where
  toFun := bit
  invFun u := Finset.univ.filter fun i => u i = true
  left_inv := by
    intro s
    ext i
    simp
  right_inv := by
    intro u
    ext i
    simp [bit]

/-- In full dimension the boundary labels exhaust the vertices. -/
def IsBoundary.labelEquiv (h : B.IsBoundary P) (hd : P.dim = k) : Label k ≃ VertexType P :=
  Equiv.ofBijective (fun s => ⟨B.x s, h.vertices s⟩)
    ⟨fun _ _ he => B.injective (congrArg Subtype.val he), fun v =>
      (h.all_vertices hd v.property).imp (fun _ he => Subtype.ext he)⟩

/-- The ambient facet determined by the specified coordinate side. -/
def IsBoundary.facet (h : B.IsBoundary P) (hd : P.dim = k) (i : Fin k) (b : Bool) :
    FacetType P :=
  ⟨⟨B.side i b, h.face i b⟩, by
    change faceDim (B.side i b) + 1 = P.dim
    rw [h.dim]
    have := i.isLt
    omega⟩

theorem IsBoundary.cube (h : B.IsBoundary P) (hd : P.dim = k) (hk : 1 ≤ k) :
    CombinatoriallyEquivalent P (standardCube k) := by
  let e := (h.labelEquiv hd).symm.trans ((bitEquiv k).trans (cubeVertexEquiv k))
  have hm (i : Fin k) (b : Bool) (x : VertexType P) :
      (e x).val ∈ (cubeSide k hk i b).val.val ↔ x.val ∈ B.side i b := by
    obtain ⟨s, rfl⟩ := (h.labelEquiv hd).surjective x
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    change vertIper (bit s) ∈ (cubeSide k hk i b).val.val ↔ B.x s ∈ B.side i b
    rw [mem_cubeSide, h.label_mem_side]
  refine ⟨faceOrderIsoOfFacetIncidence e ?_ ?_⟩
  · intro F
    obtain ⟨i, b, he⟩ := h.facet_eq_side hd F
    exact ⟨cubeSide k hk i b, fun x => he.symm ▸ hm i b x⟩
  · intro G
    obtain ⟨i, b, rfl⟩ := exists_cubeSide k hk G
    exact ⟨h.facet hd i b, hm i b⟩

end CubeFrame

/-- The no-missing-facet lemma, including dimension four. -/
theorem NoMissing.cube (hno : NoMissing P) (h : SharpEdge P)
    (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    CombinatoriallyEquivalent P (standardCube P.dim) := by
  obtain ⟨B, hb⟩ := hno.full_boundary h hc hd
  exact hb.cube rfl (by omega)

theorem SharpEdge.cube_or_missing (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    CombinatoriallyEquivalent P (standardCube P.dim) ∨
      ∃ k, k + 1 = P.dim ∧ ∃ B : CubeFrame n k, B.Missing P := by
  by_cases hn : NoMissing P
  · exact Or.inl (hn.cube h hc hd)
  right
  unfold NoMissing at hn
  push Not at hn
  obtain ⟨k, hk, B, hb, hbad⟩ := hn
  exact ⟨k, hk, B, hb, fun h => hbad h.1 h.2⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
