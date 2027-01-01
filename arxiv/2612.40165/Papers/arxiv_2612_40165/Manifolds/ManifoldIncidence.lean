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

public import Papers.arxiv_2612_40165.Manifolds.HomologyManifold
public import Papers.arxiv_2612_40165.Simplicial.LowerBound

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Links in a normal cubical pseudomanifold

The vertices of the link of `v` are its neighbours. We use the finite family
of maximal simplices in this link so that the simplicial lower bound theorem
applies directly. A gallery in the star of a cube induces a gallery in the
link of its simplex, even for the empty simplex.
-/

noncomputable section

namespace Cubical.PL.CubeComplex

open Cubical.Simplicial

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

/-- The family of simplicial facets in the vertex link. -/
def linkFacets (m : ℕ) (v : V) : Finset (Finset (K.Neighbor v)) :=
  Finset.univ.filter fun t => ∃ F : K.Facet m, v ∈ F.val.val ∧ K.neighborSimplex F.val v = t

theorem mem_linkFacets {m : ℕ} {v : V} {t : Finset (K.Neighbor v)} :
    t ∈ K.linkFacets m v ↔ ∃ F : K.Facet m, v ∈ F.val.val ∧ K.neighborSimplex F.val v = t := by
  simp only [linkFacets, Finset.mem_filter, Finset.mem_univ, true_and]

theorem linkFacets_pure (m : ℕ) (v : V) : Pure m id (K.linkFacets m v) := by
  intro t ht
  obtain ⟨F, hv, rfl⟩ := K.mem_linkFacets.mp ht
  exact (K.neighborSimplex_card F.val v hv).trans F.property

/-- All subsets occur, including the empty simplex at the vertex itself. -/
theorem subface_of_linkFacet {m : ℕ} {v : V} {a : Finset (K.Neighbor v)}
    (ha : ∃ t ∈ K.linkFacets m v, a ⊆ t) :
    ∃ R : K.Cell, v ∈ R.val ∧ K.neighborSimplex R v = a := by
  obtain ⟨t, ht, hat⟩ := ha
  obtain ⟨F, hv, rfl⟩ := K.mem_linkFacets.mp ht
  have hsub : a.image Subtype.val ⊆ K.neighborFace F.val.val v := by
    rw [← K.image_neighborSimplex F.val v]
    exact Finset.image_subset_image hat
  obtain ⟨R, _, hR, he⟩ := K.neighborFace_subface F.val v hv _ hsub
  exact ⟨R, hR, Finset.image_injective Subtype.val_injective
    ((K.image_neighborSimplex R v).trans he)⟩

variable {K} {m : ℕ}

theorem NormalIncidence.linkFacets_nonempty (hK : K.NormalIncidence m) (v : V) :
    (K.linkFacets m v).Nonempty := by
  obtain ⟨F, hv⟩ := hK.connectedFacetCover.vertex_in_facet v
  exact ⟨_, K.mem_linkFacets.mpr ⟨F, hv, rfl⟩⟩

/-- The simplices with `i` vertices are in bijection with `i`-cubes through `v`. -/
theorem NormalIncidence.link_face_card (hK : K.NormalIncidence m) (v : V) (i : ℕ) :
    (Cubical.Simplicial.faces (K.linkFacets m v) i).card =
      (Finset.univ.filter fun F : K.Facet i => v ∈ F.val.val).card := by
  symm
  apply Finset.card_bij (fun F _ => K.neighborSimplex F.val v)
  · intro F hF
    have hv := (Finset.mem_filter.mp hF).2
    obtain ⟨G, hG⟩ := hK.pure F.val
    exact (mem_faces _ _ _).mpr ⟨(K.neighborSimplex_card F.val v hv).trans F.property,
      _, K.mem_linkFacets.mpr ⟨G, hG hv, rfl⟩, K.neighborSimplex_mono hG v⟩
  · intro F hF G hG h
    exact Subtype.ext ((K.neighborSimplex_eq_iff F.val G.val v
      (Finset.mem_filter.mp hF).2 (Finset.mem_filter.mp hG).2).mp h)
  · intro t ht
    obtain ⟨htc, ht'⟩ := (mem_faces _ _ _).mp ht
    obtain ⟨R, hv, rfl⟩ := K.subface_of_linkFacet ht'
    exact ⟨⟨R, (K.neighborSimplex_card R v hv).symm.trans htc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Count pairs `(vertex, i-cube)` by either coordinate. -/
theorem NormalIncidence.sum_link_faces (hK : K.NormalIncidence m) (i : ℕ) :
    (∑ v, (Cubical.Simplicial.faces (K.linkFacets m v) i).card) = 2 ^ i * K.faceNumber i := by
  simp_rw [hK.link_face_card, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcard (F : K.Facet i) : (∑ v, if v ∈ F.val.val then 1 else 0 : ℕ) = 2 ^ i := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have he : Finset.univ.filter (fun v => v ∈ F.val.val) = F.val.val := by ext; simp
    rw [he, K.cell_vertex_card F.val, F.property]
  simp_rw [hcard]
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]
  rfl

theorem NormalIncidence.sum_link_vertices (hK : K.NormalIncidence m) :
    (∑ v, (vertices id (K.linkFacets m v)).card) = 2 * K.faceNumber 1 := by
  simpa only [faces_one_card, pow_one] using hK.sum_link_faces 1

theorem NormalIncidence.sum_link_facets (hK : K.NormalIncidence m) :
    (∑ v, (K.linkFacets m v).card) = 2 ^ m * K.faceNumber m := by
  simpa only [faces_top (K.linkFacets_pure m _)] using hK.sum_link_faces m

end Cubical.PL.CubeComplex

end

end Papers.arxiv_2612_40165
