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

public import Papers.arxiv_2612_40165.Equality.Boundary

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Completing a minimal clique

The lower sides and translated upper sides glue to a cube boundary.
If the clique has `d-1` directions and this boundary is filled, then its
filling has exactly these directions at the base. This raises the
clique threshold by one whenever no facet is missing.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical

variable {n k : ℕ} {P : ConvexPolytope n} {v : VertexType P}
    {s : Finset (VertexType P)}

/-- There is no missing facet in the face lattice of `P`. -/
def NoMissing (P : ConvexPolytope n) : Prop :=
  ∀ {k}, k + 1 = P.dim → ∀ B : CubeFrame n k, B.IsBoundary P →
    P.IsFace B.body ∧ faceDim B.body = k

theorem AllCorners.completion (hall : AllCorners P k) (h : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (hk : 4 ≤ k) (hkd : k ≤ P.dim)
    (hcl : CornerClique v s) (hcard : s.card = k) :
    ∃ B : CubeFrame n k, B.IsBoundary P ∧ v.val ∈ B.body ∧ ∀ x ∈ s, x.val ∈ B.body := by
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hcard)).symm
  let a := fun i => (e i).val
  have ha : Function.Injective a := fun _ _ he => e.injective (Subtype.ext he)
  have he : Finset.univ.image a = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  obtain ⟨L⟩ := hall.lower_sides hc (by omega) hkd a ha (v := v) (by rwa [he])
  obtain ⟨U, hU, hgeo⟩ := L.upper_sides h hc hd hall hk hkd
  obtain ⟨x, hl, hu⟩ := hU.assemble (h.pair_bound hc hd) (by simpa using hk)
  have ha' : Assembly L.tile U x := ⟨hl, hu⟩
  have hi := ha'.injective (by rw [Fintype.card_fin]; omega)
  let B := CubeFrame.ofLabels x hi
  refine ⟨B, CubeFrame.boundary_of_assembly ha' hi L.geometric hgeo, ?_, ?_⟩
  · let i : Fin k := ⟨0, by omega⟩
    have hv : x ∅ = v := (hl _ i (Finset.notMem_empty _)).trans (L.base i)
    rw [← hv]
    exact B.mem_body ∅
  · intro y hy
    rw [← he] at hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hij, _⟩ := third (by rw [Fintype.card_fin]; omega) j j
    have hv : x {j} = a j := (hl _ i (by simpa using hij)).trans (L.axes i j hij.symm)
    rw [← hv]
    exact B.mem_body {j}

theorem CornerClique.realized_if_filled (hcl : CornerClique v s) (hc : IsCubical P)
    (hd : 2 ≤ P.dim) (hs : s.card < P.dim) {F : Set (E n)} (hf : P.IsFace F)
    (hdF : faceDim F = s.card) (hv : v.val ∈ F) (ha : ∀ a ∈ s, a.val ∈ F) :
    AtCorner v s F := by
  let t := Finset.univ.filter (fun a : VertexType P => a.val ∈ F ∧ (polytopeGraph P).Adj v a)
  have ht (a) : a ∈ t ↔ a.val ∈ F ∧ (polytopeGraph P).Adj v a := by simp [t]
  have hcard : t.card = s.card := by
    rw [← Fintype.card_coe]
    let e : t ≃ {a : VertexType P // a.val ∈ F ∧ (polytopeGraph P).Adj v a} :=
      Equiv.subtypeEquivRight ht
    rw [Fintype.card_congr e, hc.face_neighbor_card P hd hf (by omega) v hv, hdF]
  have hsub : s ⊆ t := fun a hm => (ht a).mpr ⟨ha a hm, hcl.adj a hm⟩
  have he := Finset.eq_of_subset_of_card_le hsub hcard.le
  exact ⟨hf, hv, hdF, fun a => by rw [he, ht, and_comm]⟩

theorem NoMissing.all_corners_high (hno : NoMissing P) (h : SharpEdge P) (hc : IsCubical P)
    (hd : 5 ≤ P.dim) : AllCorners P P.dim := by
  intro v s hcl hs
  have hall := h.small_corners hc (by omega)
  by_cases hlt : s.card < P.dim - 1
  · exact hall v s hcl hlt
  have hk : s.card = P.dim - 1 := by omega
  obtain ⟨B, hb, hv, ha⟩ := hall.completion h hc (by omega) (by omega) (by omega) hcl hk
  obtain ⟨hf, hdF⟩ := hno (by omega) B hb
  exact ⟨B.body, hcl.realized_if_filled hc (by omega) hs hf (hdF.trans hk.symm) hv ha⟩

theorem AllCorners.full_boundary (hall : AllCorners P P.dim) (h : SharpEdge P)
    (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    ∃ B : CubeFrame n P.dim, B.IsBoundary P := by
  obtain ⟨v, hv⟩ := h.exists_simple (by omega)
  obtain ⟨B, hb, _⟩ := hall.completion h hc hd hd le_rfl
    (corner_clique_of_degree v (by omega) hv)
    (((polytopeGraph P).card_neighborFinset_eq_degree v).trans hv)
  exact ⟨B, hb⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
