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

public import Papers.arxiv_2612_40165.Manifolds.ManifoldIncidence

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The simplicial lower bound hypotheses at every vertex

A ridge of a simplicial link corresponds to a ridge of the cubical complex.
The two incident cubes give its two facets. Galleries in the star of a cell
give connectivity after passing to the link and removing the fixed simplex.
-/

noncomputable section

namespace Cubical.PL.CubeComplex

open Cubical.Simplicial

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] {K : CubeComplex V} {m : ℕ}

private theorem link_mem_of_le {R S : K.Cell} {v : V} (hv : v ∈ R.val)
    (hRS : R ≤ S) (hS : K.dimension S.val = m) :
    K.neighborSimplex S v \ K.neighborSimplex R v ∈
      link (K.linkFacets m v) (K.neighborSimplex R v) := by
  refine (mem_link _ _ _).mpr ⟨Finset.disjoint_sdiff, ?_⟩
  rw [Finset.union_sdiff_of_subset (K.neighborSimplex_mono hRS v)]
  exact K.mem_linkFacets.mpr ⟨⟨S, hS⟩, hRS hv, rfl⟩

private theorem lift_link_facet {R : K.Cell} {v : V} (hv : v ∈ R.val)
    {t : Finset (K.Neighbor v)}
    (ht : t ∈ link (K.linkFacets m v) (K.neighborSimplex R v)) :
    ∃ F : K.Facet m, R ≤ F.val ∧ K.neighborSimplex F.val v \ K.neighborSimplex R v = t := by
  obtain ⟨hdis, hmem⟩ := (mem_link _ _ _).mp ht
  obtain ⟨F, hvF, he⟩ := K.mem_linkFacets.mp hmem
  refine ⟨F, (K.neighborSimplex_subset_iff _ _ _ hv hvF).mp ?_, ?_⟩
  · rw [he]
    exact Finset.subset_union_left
  · rw [he]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun hx =>
      ⟨Or.inr hx, fun ha => Finset.disjoint_left.mp hdis ha hx⟩⟩

/-- Ridges of all links, including the vertex link itself, have degree two. -/
theorem NormalIncidence.link_ridge_degree_two (hK : K.NormalIncidence m)
    (v : V) (a : Finset (K.Neighbor v)) :
    RidgeDegreeTwo (link (K.linkFacets m v) a) := by
  intro r
  let L := link (K.linkFacets m v) a
  let D := L.filter fun t => r ∈ simplexBoundary t
  change D.card = 0 ∨ D.card = 2
  by_cases hn : D.Nonempty
  · right
    obtain ⟨t, ht⟩ := hn
    obtain ⟨htL, hrt⟩ := Finset.mem_filter.mp ht
    obtain ⟨had, hat⟩ := (mem_link _ _ _).mp htL
    obtain ⟨hrs, hrc⟩ := mem_simplexBoundary_iff.mp hrt
    have har : Disjoint a r := had.mono_right hrs
    obtain ⟨R, hv, he⟩ := K.subface_of_linkFacet
      ⟨_, hat, Finset.union_subset_union (Finset.Subset.refl a) hrs⟩
    have hr : K.dimension R.val + 1 = m := by
      have hm : (a ∪ t).card = m := K.linkFacets_pure m v _ hat
      rw [Finset.card_union_of_disjoint had] at hm
      rw [← K.neighborSimplex_card R v hv, he, Finset.card_union_of_disjoint har]
      omega
    have hd (S : K.Cofaces R) : K.dimension S.val.val = m := by
      obtain ⟨F, hF⟩ := hK.pure S.val
      have hle := (K.dimension_mono _ _ hF).trans_eq F.property
      have hlt := K.dimension_lt_of_lt R S.val S.property
      omega
    have hsub (S : K.Cofaces R) : a ∪ r ⊆ K.neighborSimplex S.val v := by
      rw [← he]
      exact K.neighborSimplex_mono S.property.le v
    have ha (S : K.Cofaces R) : a ⊆ K.neighborSimplex S.val v :=
      Finset.subset_union_left.trans (hsub S)
    have hsize : (Finset.univ : Finset (K.Cofaces R)).card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK.ridgeCard R hr]
    rw [← hsize]
    symm
    apply Finset.card_bij (fun S _ => K.neighborSimplex S.val v \ a)
    · intro S _
      have hvs := S.property.le hv
      refine Finset.mem_filter.mpr ⟨(mem_link _ _ _).mpr ⟨Finset.disjoint_sdiff, ?_⟩,
        mem_simplexBoundary_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Finset.union_sdiff_of_subset (ha S)]
        exact K.mem_linkFacets.mpr ⟨⟨S.val, hd S⟩, hvs, rfl⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨hsub S (Finset.mem_union_right _ hx),
          fun h => Finset.disjoint_left.mp har h hx⟩
      · rw [Finset.card_sdiff_of_subset (ha S), K.neighborSimplex_card _ _ hvs, hd]
        rw [← K.neighborSimplex_card R v hv, he, Finset.card_union_of_disjoint har] at hr
        omega
    · intro S _ T _ h
      apply Subtype.ext
      apply (K.neighborSimplex_eq_iff S.val T.val v (S.property.le hv) (T.property.le hv)).mp
      exact (Finset.union_sdiff_of_subset (ha S)).symm.trans
        ((congrArg (fun u => a ∪ u) h).trans (Finset.union_sdiff_of_subset (ha T)))
    · intro u hu
      obtain ⟨huL, hru⟩ := Finset.mem_filter.mp hu
      obtain ⟨hau, hmem⟩ := (mem_link _ _ _).mp huL
      obtain ⟨F, hvF, heF⟩ := K.mem_linkFacets.mp hmem
      have hRF : R ≤ F.val := by
        apply (K.neighborSimplex_subset_iff R F.val v hv hvF).mp
        rw [he, heF]
        exact Finset.union_subset_union (Finset.Subset.refl _) (simplexBoundary_subset hru)
      have hlt : R < F.val := lt_of_le_of_ne hRF (by
        intro e
        have hdim := congrArg (fun T : K.Cell => K.dimension T.val) e
        have := F.property
        omega)
      refine ⟨⟨F.val, hlt⟩, Finset.mem_univ _, ?_⟩
      change K.neighborSimplex F.val v \ a = u
      rw [heF]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun hx =>
        ⟨Or.inr hx, fun h => Finset.disjoint_left.mp hau h hx⟩⟩
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn))

theorem NormalIncidence.linkFacets_ridgeDegreeTwo (hK : K.NormalIncidence m) (v : V) :
    RidgeDegreeTwo (K.linkFacets m v) := by
  simpa only [link_empty] using hK.link_ridge_degree_two v ∅

private theorem link_step_ridge {R T F : K.Cell} {v : V} (hv : v ∈ R.val)
    (hRT : R ≤ T) (hTF : T ≤ F) (hd : K.dimension T.val + 1 = K.dimension F.val) :
    K.neighborSimplex T v \ K.neighborSimplex R v ∈
      simplexBoundary (K.neighborSimplex F v \ K.neighborSimplex R v) := by
  refine mem_simplexBoundary_iff.mpr ⟨Finset.sdiff_subset_sdiff
    (K.neighborSimplex_mono hTF v) (Finset.Subset.refl _), ?_⟩
  rw [Finset.card_sdiff_of_subset (K.neighborSimplex_mono hRT v),
    Finset.card_sdiff_of_subset (K.neighborSimplex_mono (hRT.trans hTF) v),
    K.neighborSimplex_card R v hv, K.neighborSimplex_card T v (hRT hv),
    K.neighborSimplex_card F v (hTF (hRT hv))]
  have := K.dimension_mono R T hRT
  omega

/-- A gallery in the star descends to one in the link by deleting the
vertices of its fixed simplex. -/
theorem NormalIncidence.link_connected (hK : K.NormalIncidence m)
    (v : V) (R : K.Cell) (hv : v ∈ R.val) :
    (facetGraph (link (K.linkFacets m v) (K.neighborSimplex R v))).Connected := by
  let L := link (K.linkFacets m v) (K.neighborSimplex R v)
  let down (F : K.Facet m) (h : R ≤ F.val) : {t // t ∈ L} :=
    ⟨K.neighborSimplex F.val v \ K.neighborSimplex R v, link_mem_of_le hv h F.property⟩
  obtain ⟨F, hF⟩ := hK.pure R
  let _ : Nonempty {t // t ∈ L} := ⟨down F hF⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨A, hA, ha⟩ := lift_link_facet hv a.property
  obtain ⟨B, hB, hb⟩ := lift_link_facet hv b.property
  have lift {G : K.Facet m} (h : Relation.ReflTransGen (K.starStep m R) A G) :
      ∀ hG : R ≤ G.val, (facetGraph L).Reachable (down A hA) (down G hG) := by
    induction h with
    | refl => intro _; exact .refl _
    | @tail X Y _ step ih =>
      intro hY
      obtain ⟨T, hRT, hTX, hTY, hd⟩ := step
      have hX := hRT.trans hTX
      apply (ih hX).trans
      by_cases he : down X hX = down Y hY
      · rw [he]
      exact SimpleGraph.Adj.reachable (G := facetGraph L)
        ⟨he, _, link_step_ridge hv hRT hTX (hd.trans X.property.symm),
          link_step_ridge hv hRT hTY (hd.trans Y.property.symm)⟩
  have ha' : down A hA = a := Subtype.ext ha
  have hb' : down B hB = b := Subtype.ext hb
  rw [← ha', ← hb']
  exact lift (hK.starGallery R A B hA hB) hB

theorem NormalIncidence.linkFacets_hasCircuitLinks (hK : K.NormalIncidence m) (v : V) :
    HasCircuitLinks m (K.linkFacets m v) := by
  intro a ha _
  obtain ⟨R, hv, rfl⟩ := K.subface_of_linkFacet ha
  exact facetCircuit_of_ridgeDegreeTwo_connected (hK.link_ridge_degree_two v _)
    (hK.link_connected v R hv)

end Cubical.PL.CubeComplex

end

end Papers.arxiv_2612_40165
