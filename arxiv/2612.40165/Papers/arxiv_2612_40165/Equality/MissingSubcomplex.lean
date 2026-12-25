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

public import Papers.arxiv_2612_40165.Equality.BoundaryCopy

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Missing facets as unlabelled subcomplexes

The statements in §4 count subcomplexes of the face poset. A cube has many
labellings. Passing to the image of the embedding removes this multiplicity.
The support of this image recovers the geometric cut by taking its convex hull.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope CubeFrame

variable {n k : ℕ} {P : ConvexPolytope n} {B : CubeFrame n k} {H : CutPlane n}

/-- The union of the faces of a subcomplex. -/
def BoundaryCopy.support (U : Set (FaceType P)) : Set (E n) :=
  {x | ∃ G ∈ U, x ∈ G.val}

theorem BoundaryCopy.Spans.points {T : BoundaryCopy P (standardCube k)}
    (ht : T.Spans B) (h : Section P B H) (hk : 1 ≤ k) :
    (B.points : Set (E n)) ⊆ BoundaryCopy.support (Set.range T.embed) := by
  intro x hx
  obtain ⟨s, rfl⟩ := (B.mem_points x).mp hx
  let i : Fin k := ⟨0, hk⟩
  let G : FaceType P := ⟨B.side i (bit s i), h.boundary.face _ _⟩
  exact ⟨G, (ht G).mpr (h.side_strict i (bit s i)),
    (h.boundary.label_mem_side i (bit s i) s).mpr rfl⟩

theorem BoundaryCopy.Spans.hull {T : BoundaryCopy P (standardCube k)}
    (ht : T.Spans B) (h : Section P B H) (hk : 1 ≤ k) :
    convexHull ℝ (BoundaryCopy.support (Set.range T.embed)) = B.body := by
  refine Set.Subset.antisymm ?_ (convexHull_mono (ht.points h hk))
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro x ⟨G, hg, hx⟩
  exact ((ht G).mp hg).1 hx

/-- Lemma 4.2. The elements counted are distinct downward-closed sets of faces.
Each contains the specified vertex and fails to bound an actual facet. -/
theorem SharpEdge.distinct_missing_facets_four (hs : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (v : VertexType P) :
    ∃ S : Finset (Set (FaceType P)), (polytopeGraph P).degree v - 4 ≤ S.card ∧
      ∀ U ∈ S, v.val ∈ BoundaryCopy.support U ∧
        ∃ T : BoundaryCopy P (standardCube 3), T.Missing ∧ Set.range T.embed = U := by
  classical
  obtain ⟨F, hcF, hF⟩ := hs.missing_count_four hc hd v
  choose A hm he using fun f : F => (hF f.val f.property).2
  choose J hj using fun f : F => (hm f).1.flat_section (by decide) (by omega)
  choose T ht using fun f : F => (hj f).boundary_copy (by decide)
  let subcomplex (f : F) := Set.range (T f).embed
  have hh (f : F) : convexHull ℝ (BoundaryCopy.support (subcomplex f)) = f.val :=
    ((ht f).hull (hj f) (by decide)).trans (he f)
  have hi : Function.Injective subcomplex := by
    intro f g hfg
    apply Subtype.ext
    rw [← hh f, ← hh g, hfg]
  refine ⟨Finset.univ.image subcomplex, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe]
    exact hcF
  · intro U hU
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨?_, T f, ((ht f).missing_iff (hj f) (by decide)).mpr (hm f), rfl⟩
    have hv : v.val ∈ (A f).body := by rw [he]; exact (hF f.val f.property).1
    exact (ht f).points (hj f) (by decide)
      (((A f).mem_points _).mpr (((hm f).1.vertex_mem_body v.property).mp hv))

/-- Lemma 4.3. Exclude only missing subcomplexes in the original face poset. -/
theorem SharpEdge.cube_of_no_missing_subcomplex (hs : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (h : ∀ {k}, k + 1 = P.dim →
      ∀ T : BoundaryCopy P (standardCube k), ¬ T.Missing) :
    CombinatoriallyEquivalent P (standardCube P.dim) :=
  NoMissing.cube ((noMissing_iff_boundary_copies hd).mpr h) hs hc hd

/-- Lemma 4.4. The *given subcomplex* bounds the common facet of the two
smaller cubical polytopes. Its hull is the entire affine section. -/
theorem BoundaryCopy.Missing.cut {T : BoundaryCopy P (standardCube k)}
    (hm : T.Missing) (hc : IsCubical P) (hd : 4 ≤ P.dim) (hk : k + 1 = P.dim) :
    ∃ Q L R : ConvexPolytope n,
      Q.toSet = convexHull ℝ (BoundaryCopy.support (Set.range T.embed)) ∧
      (∀ G : FaceType P, G ∈ Set.range T.embed ↔ G.val ⊂ Q.toSet) ∧
      CombinatoriallyEquivalent Q (standardCube k) ∧ Q.dim = k ∧
      P.toSet ∩ (affineSpan ℝ Q.toSet : Set (E n)) = Q.toSet ∧
      L.toSet ∪ R.toSet = P.toSet ∧ L.toSet ∩ R.toSet = Q.toSet ∧
      L.IsFace Q.toSet ∧ R.IsFace Q.toSet ∧ L.dim = P.dim ∧ R.dim = P.dim ∧
      L.vertices.card < P.vertices.card ∧ R.vertices.card < P.vertices.card ∧
      IsCubical L ∧ IsCubical R ∧
      secondCubicalG P = secondCubicalG L + secondCubicalG R := by
  have ht := T.spans_frame (by omega) hk
  have hb := (T.missing_iff_frame (by omega) hk).mp hm
  obtain ⟨J, h, ha, hq, hu, hi, hl, hr, hdl, hdr, hsl, hsr, hcl, hcr, hg⟩ :=
    hb.cut hc hd hk
  exact ⟨h.middle, h.piece, h.flip.piece, (ht.hull h (by omega)).symm,
    ht, hq, h.dim, ha, hu, hi, hl, hr, hdl, hdr, hsl, hsr, hcl, hcr, hg⟩

end PolytopeGeometry

end Papers.arxiv_2612_40165
