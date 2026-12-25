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

public import Papers.arxiv_2612_40165.Equality.CopyFrame
public import Papers.arxiv_2612_40165.Equality.NoMissing

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Missing facets in the face poset

A labelled boundary and a copy of the boundary complex describe the same
subcomplex if the image consists of precisely the faces strictly contained
in the convex hull of the labels. We establish the correspondence in both
directions, including the condition that no actual facet fills the boundary.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope CubeFrame

variable {n k : ℕ} {P : ConvexPolytope n} {B : CubeFrame n k} {H : CutPlane n}

/-- The proper faces of the common section give the whole subcomplex. -/
def BoundaryCopy.Spans (T : BoundaryCopy P (standardCube k)) (B : CubeFrame n k) : Prop :=
  ∀ G : FaceType P, G ∈ Set.range T.embed ↔ G.val ⊂ B.body

theorem CubeFrame.Section.side_strict (h : Section P B H) (i : Fin k) (b : Bool) :
    B.side i b ⊂ B.body := by
  apply (B.side_subset i b).ssubset_of_ne
  intro he
  have he' := congrArg faceDim he
  rw [h.boundary.dim, h.dim] at he'
  have := i.isLt
  omega

/-- Starting with the order embedding, recover the subcomplex from the labels. -/
theorem BoundaryCopy.spans_frame (T : BoundaryCopy P (standardCube k))
    (hk : 3 ≤ k) (hd : k + 1 = P.dim) : T.Spans (T.frame (by omega)) := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨H, h⟩ := (T.isBoundary hk').flat_section hk hd
  intro G
  rw [T.range_iff_side hk' G]
  constructor
  · rintro ⟨i, b, hs⟩
    exact lt_of_le_of_lt hs (h.side_strict i b)
  · intro hs
    have hg : h.middle.IsFace G.val :=
      face_in_smaller G.property h.boundary.body_subset hs.1
    exact h.middle_boundary.proper_in_side h.dim hg hs

/-- In the other direction, the face isomorphism of the section restricts
to an embedding in the ambient face lattice, with downward closed image. -/
theorem CubeFrame.Section.boundary_copy (h : Section P B H) (hk : 1 ≤ k) :
    ∃ T : BoundaryCopy P (standardCube k), T.Spans B := by
  obtain ⟨e⟩ := h.middle_cube hk
  have hd : h.middle.dim = (standardCube k).dim :=
    h.dim.trans (BoundaryCopy.cube_dimension hk).symm
  have proper (F : ProperFaces (standardCube k)) : (e.symm F.val).val ⊂ B.body := by
    apply (proper_iff_smaller_dim (e.symm F.val).property).mpr
    rw [faceOrderIso_dimension, hd]
    exact F.property
  let f : ProperFaces (standardCube k) ↪o FaceType P := {
    toFun := fun F => ⟨(e.symm F.val).val, h.middle_proper (e.symm F.val).property (proper F)⟩
    inj' := by
      intro F G he
      have he' := congrArg (fun x : FaceType P => x.val) he
      exact Subtype.ext (e.symm.injective (Subtype.ext he'))
    map_rel_iff' := by
      intro F G
      exact e.symm.le_iff_le }
  have image (G : FaceType P) : G ∈ Set.range f ↔ G.val ⊂ B.body := by
    constructor
    · rintro ⟨F, rfl⟩
      exact proper F
    · intro hg
      let g : FaceType h.middle :=
        ⟨G.val, face_in_smaller G.property h.boundary.body_subset hg.1⟩
      have hp : faceDim (e g).val < (standardCube k).dim := by
        rw [faceOrderIso_dimension, ← hd]
        exact (proper_iff_smaller_dim g.property).mp hg
      refine ⟨⟨e g, hp⟩, ?_⟩
      have he := congrArg (fun x : FaceType h.middle => x.val) (e.symm_apply_apply g)
      exact Subtype.ext he
  refine ⟨⟨f, ?_⟩, image⟩
  intro F G hl
  exact (image G).mpr (lt_of_le_of_lt hl (proper F))

/-- The order-theoretic and geometric tests for a missing facet agree. -/
theorem BoundaryCopy.Spans.missing_iff {T : BoundaryCopy P (standardCube k)}
    (ht : T.Spans B) (h : Section P B H) (hk : 1 ≤ k) :
    T.Missing ↔ B.Missing P := by
  constructor
  · intro hm
    refine ⟨h.boundary, ?_⟩
    rintro ⟨hf, hd⟩
    exact hm ⟨⟨⟨B.body, hf⟩, by change faceDim B.body + 1 = P.dim; rw [hd, h.codim]⟩, ht⟩
  · rintro hm ⟨A, ha⟩
    let i : Fin k := ⟨0, hk⟩
    have hall (s : Label k) : B.x s ∈ A.val.val := by
      let G : FaceType P := ⟨B.side i (bit s i), h.boundary.face _ _⟩
      have hl := (ha G).mp ((ht G).mpr (h.side_strict i (bit s i)))
      exact hl.le ((h.boundary.label_mem_side i (bit s i) s).mpr rfl)
    have hd : faceDim A.val.val = k := by
      have := A.property.trans h.codim.symm
      exact Nat.add_right_cancel this
    have he : B.body = A.val.val := by
      refine Set.Subset.antisymm ?_
        (h.boundary.section_subset hall A.val.property.1.isExtreme.subset hd)
      apply convexHull_min _ (A.val.property.1.convex (convex_convexHull ℝ _))
      intro x hx
      obtain ⟨s, rfl⟩ := (B.mem_points x).mp hx
      exact hall s
    exact hm.2 ⟨he.symm ▸ A.val.property, h.dim⟩

theorem BoundaryCopy.missing_iff_frame (T : BoundaryCopy P (standardCube k))
    (hk : 3 ≤ k) (hd : k + 1 = P.dim) :
    T.Missing ↔ (T.frame (by omega)).Missing P := by
  obtain ⟨H, h⟩ := (T.isBoundary (by omega)).flat_section hk hd
  exact (T.spans_frame hk hd).missing_iff h (by omega)

/-- The hypothesis in Lemma 4.3 excludes exactly the missing subcomplexes
of the manuscript, with no labelling or realization hypothesis on them. -/
theorem noMissing_iff_boundary_copies (hd : 4 ≤ P.dim) :
    NoMissing P ↔ ∀ {k}, k + 1 = P.dim →
      ∀ T : BoundaryCopy P (standardCube k), ¬ T.Missing := by
  constructor
  · intro h k hk T hm
    have h' := (T.missing_iff_frame (by omega) hk).mp hm
    exact h'.2 (h hk _ h'.1)
  · intro h k hk B hb
    obtain ⟨H, hs⟩ := hb.flat_section (by omega) hk
    obtain ⟨T, ht⟩ := hs.boundary_copy (by omega)
    by_contra hn
    exact h hk T ((ht.missing_iff hs (by omega)).mpr ⟨hb, hn⟩)

end PolytopeGeometry

end Papers.arxiv_2612_40165
