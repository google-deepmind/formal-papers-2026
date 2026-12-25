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

public import Papers.arxiv_2612_40165.ConeSeven.Boxes
public import Papers.arxiv_2612_40165.ConeSeven.VertexMinimum
public import Papers.arxiv_2612_40165.Stacking.Poset
public import Papers.arxiv_2612_40165.Cube.Subfaces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Detecting geometric cubicality with Boolean labels

It suffices to classify the proper maximizing sets by boxes with at most
`d - 1` free signs. Along a chain of strict face inclusions, the free count
strictly increases. Thus a facet uses exactly `d - 1` free signs, and each
of its facets fixes one more. Conversely, every one of those sides occurs:
separate a labelled vertex from the vertex obtained by flipping just that
sign. The proof uses the actual geometric separation theorem, with no
assumption that all subboxes are exposed.
-/

open Set Cubical Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n} {I : Type*}

/-- A geometric polytope whose facets are coordinate sides under a
vertex bijection is a cube. Separation supplies the converse incidence. -/
theorem cube_of_facet_sides {k : ℕ} (hk : 1 ≤ k)
    (e : VertexType P ≃ Cube.Vertex k)
    (hs : ∀ F : FacetType P, ∃ i b, ∀ v, v.val ∈ F.val.val ↔ e v i = b) :
    CombinatoriallyEquivalent P (standardCube k) := by
  refine ⟨faceOrderIsoOfFacetIncidence (e.trans (cubeVertexEquiv k)) ?_ ?_⟩
  · intro F
    obtain ⟨i, b, hi⟩ := hs F
    refine ⟨cubeSide k hk i b, fun v => ?_⟩
    change vertIper (e v) ∈ (cubeSide k hk i b).val.val ↔ _
    rw [mem_cubeSide, hi]
  intro G
  obtain ⟨i, b, hG⟩ := exists_cubeSide k hk G
  let v := e.symm (fun _ => b)
  let w := e.symm (Cube.flip (fun _ => b) i)
  have he : e v = fun _ => b := e.apply_symm_apply _
  have hw : e w = Cube.flip (fun _ => b) i := e.apply_symm_apply _
  have hne : w.val ∉ ({v.val} : Set (E n)) := by
    intro h
    have hh := congrFun (congrArg e (Subtype.ext (Set.mem_singleton_iff.mp h) : w = v)) i
    simp [he, hw, Cube.flip] at hh
  obtain ⟨F, hvF, hwF⟩ := facet_separating_face P (vertex_isFace P v.property)
    (subset_convexHull ℝ _ w.property) hne
  obtain ⟨j, c, hj⟩ := hs F
  have hc : b = c := by simpa [he] using (hj v).mp (hvF (Set.mem_singleton v.val))
  have hij : j = i := by
    by_contra hji
    apply hwF
    rw [hj, hw]
    simp [Cube.flip, hji, hc]
  refine ⟨F, fun u => ?_⟩
  rw [hG]
  change vertIper (e u) ∈ (cubeSide k hk i b).val.val ↔ _
  rw [mem_cubeSide, hj, hij, hc]

namespace BoxFaces

variable (lab : VertexType P ↪ Bits I)

/-- The labels of the vertices of a geometric subset. -/
def labels (F : Set (E n)) : Set (Bits I) :=
  lab '' {v | v.val ∈ F}

@[simp] theorem mem_labels {F : Set (E n)} (v : VertexType P) :
    lab v ∈ labels lab F ↔ v.val ∈ F :=
  lab.injective.mem_set_image

theorem labels_le {F G : FaceType P} :
    labels lab F.val ⊆ labels lab G.val ↔ F ≤ G := by
  constructor
  · intro h
    apply (faceVertices_subset_iff P F.property G.property).mp
    intro v hv
    rw [mem_faceVertices] at hv ⊢
    exact (mem_labels lab v).mp (h ((mem_labels lab v).mpr hv))
  · intro h
    exact Set.image_mono fun _ hv => h hv

/-- All proper faces are boxes of size at most the ambient boundary rank. -/
def BoxBoundary : Prop :=
  ∀ F : FaceType P, faceDim F.val < P.dim →
    ∃ (s : Bits I) (A : Finset I), labels lab F.val = box s A ∧ A.card < P.dim

/-- A chain of nonempty faces cannot be longer than a chain of their
corresponding boxes. -/
theorem rank_le (hb : BoxBoundary lab) (F : FaceType P) (hF : faceDim F.val < P.dim)
    {s : Bits I} {A : Finset I} (he : labels lab F.val = box s A) :
    faceDim F.val ≤ A.card := by
  by_cases h : 0 < faceDim F.val
  · obtain ⟨G, hGF, hd⟩ := face_has_predecessor P F h
    obtain ⟨t, B, heG, _⟩ := hb G (by omega)
    have hlt : box t B ⊂ box s A := by
      rw [← heG, ← he]
      exact ⟨(labels_le lab).mpr hGF.le, fun h' => hGF.not_ge ((labels_le lab).mp h')⟩
    have hcard := free_card_lt_of_box_lt hlt
    have hrec := rank_le hb G (by omega) heG
    omega
  omega
termination_by faceDim F.val
decreasing_by omega

/-- Restrict the same labels to one geometric face. -/
def onFace (F : FaceType P) : VertexType (facePolytope P F.property) ↪ Bits I :=
  ((faceVerticesEquiv P F.property).toEmbedding.trans
    (Function.Embedding.subtype _)).trans lab

theorem labels_onFace (F : FaceType P) (G : FaceType (facePolytope P F.property)) :
    labels (onFace lab F) G.val = labels lab G.val := by
  classical
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v.val, (Finset.mem_filter.mp v.property).1⟩, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hsub := face_subset_toSet _ G.property
    rw [facePolytope_toSet] at hsub
    exact ⟨⟨v.val, Finset.mem_filter.mpr ⟨v.property, hsub hv⟩⟩, hv, rfl⟩

theorem labels_onFace_top (F : FaceType P) :
    labels (onFace lab F) (facePolytope P F.property).toSet = labels lab F.val :=
  (labels_onFace lab F ⟨_, toSet_isFace _⟩).trans
    (congrArg (labels lab) (facePolytope_toSet P F.property))

/-- The vertex bijection from an entire labelled face onto a Boolean box. -/
def verticesEquiv {s : Bits I} {A : Finset I} (he : labels lab P.toSet = box s A) :
    VertexType P ≃ Cube.Vertex A.card := by
  let f (v : VertexType P) : ↥(box s A) :=
    ⟨lab v, he ▸ (mem_labels lab v).mpr (subset_convexHull ℝ _ v.property)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => lab.injective (congrArg Subtype.val h), ?_⟩
    intro u
    have hu := he.symm.subset u.property
    obtain ⟨v, _, h⟩ := hu
    exact ⟨v, Subtype.ext h⟩
  exact (Equiv.ofBijective f hf).trans (boxEquiv s A)

theorem verticesEquiv_apply {s : Bits I} {A : Finset I} (he : labels lab P.toSet = box s A)
    (v : VertexType P) (i : A) :
    verticesEquiv lab he v (freeIndex A i) = lab v i.val := by
  unfold verticesEquiv
  simp [boxEquiv]
  rfl

theorem cube_of_top {s : Bits I} {A : Finset I} (he : labels lab P.toSet = box s A)
    (hk : 1 ≤ A.card)
    (hh : ∀ F : FacetType P, ∃ t B, labels lab F.val.val = box t B ∧ B.card + 1 = A.card) :
    CombinatoriallyEquivalent P (standardCube A.card) := by
  apply cube_of_facet_sides hk (verticesEquiv lab he)
  intro F
  obtain ⟨t, B, hF, hc⟩ := hh F
  have hsub : box t B ⊆ box s A := by
    rw [← hF, ← he]
    exact Set.image_mono fun _ hv => face_subset_toSet P F.val.property hv
  obtain ⟨i, hi⟩ := subbox_side hsub hc
  refine ⟨freeIndex A i, t i.val, fun v => ?_⟩
  have hv := he.subset ((mem_labels lab v).mpr (subset_convexHull ℝ _ v.property))
  rw [verticesEquiv_apply, ← hi _ hv, ← hF, mem_labels]

/-- Every geometric facet has its full complement of free coordinates,
and so does every facet of that facet. -/
theorem isCubical (hb : BoxBoundary lab) (hd : 2 ≤ P.dim) : IsCubical P := by
  intro F hF hdF
  let f : FaceType P := ⟨F, hF⟩
  have hf : faceDim f.val < P.dim := by change faceDim F < P.dim; omega
  obtain ⟨s, A, he, hk⟩ := hb f hf
  have hkF : faceDim F ≤ A.card := rank_le lab hb f hf he
  rw [show P.dim - 1 = A.card by omega]
  have htop : labels (onFace lab f) (facePolytope P f.property).toSet = box s A := by
    exact (labels_onFace_top lab f).trans he
  apply cube_of_top _ htop (by omega)
  intro G
  let g : FaceType P := ⟨G.val.val, isFace_of_facePolytope P hF G.val.property⟩
  have hdg : faceDim g.val + 1 = faceDim F :=
    G.property.trans (facePolytope_dim P hF)
  obtain ⟨t, B, heG, _⟩ := hb g (by omega)
  refine ⟨t, B, (labels_onFace lab f G.val).trans heG, ?_⟩
  have hlt : box t B ⊂ box s A := by
    have hg : g < f := by
      change g.val ⊂ F
      have hsub := face_subset_toSet _ G.val.property
      rw [facePolytope_toSet] at hsub
      exact hsub.ssubset_of_ne (fun h => by
        have h' : faceDim g.val = faceDim F := congrArg faceDim h
        omega)
    rw [← heG, ← he]
    exact ⟨(labels_le lab).mpr hg.le, fun h => hg.not_ge ((labels_le lab).mp h)⟩
  have hupper := free_card_lt_of_box_lt hlt
  have hlower := rank_le lab hb g (by omega) heG
  omega

/-- For every proper face, not just for facets, the rank is the number of
free signs. The vertex count of the actual cube gives the reverse inequality. -/
theorem rank_eq (hb : BoxBoundary lab) (hd : 2 ≤ P.dim)
    (F : FaceType P) (hF : faceDim F.val < P.dim)
    {s : Bits I} {A : Finset I} (he : labels lab F.val = box s A) :
    faceDim F.val = A.card := by
  have htop : labels (onFace lab F) (facePolytope P F.property).toSet = box s A := by
    exact (labels_onFace_top lab F).trans he
  have heq := Fintype.card_congr (verticesEquiv _ htop)
  have hc := (isCubical lab hb hd).face_vertices_card P hd F.property hF
  have hp : (2 : ℕ) ^ faceDim F.val = 2 ^ A.card := by
    simpa [VertexType, Cube.Vertex, hc] using heq
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hp

end BoxFaces

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
