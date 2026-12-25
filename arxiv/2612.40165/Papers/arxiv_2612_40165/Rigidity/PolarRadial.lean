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

public import Papers.arxiv_2612_40165.ConeSeven.PolarFaces
public import Papers.arxiv_2612_40165.Geometry.SimplicialRigidity
public import Papers.arxiv_2612_40165.Rigidity.PolarAlgebra

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The polar calculation for a simplicial polytope

Number the vertices by a nonempty finite ordinal so that the volume
polynomial is in at least one variable. The normalizing factor of each
outer normal is also the support number because the original polar
inequality has right hand side one. This keeps the original placement
in the bar equations.
-/

open PaperLib.GeomHPolytope
open scoped RealInnerProductSpace _root_.Matrix

namespace PolytopeGeometry

open ConvexPolytope Cubical.Rigidity Cubical.Simplicial

variable {n d m : ℕ} {P : ConvexPolytope n}

theorem IsSimplicial.bar_in_facet (hp : IsSimplicial P) (hd : 2 ≤ P.dim)
    {q u : VertexType P → E d} (hu : IsMotion (polytopeGraph P) q u)
    (F : FacetType P) {v w : VertexType P}
    (hv : v ∈ faceVertices P F.val.val) (hw : w ∈ faceVertices P F.val.val) :
    ⟪q v - q w, u v - u w⟫ = 0 := by
  by_cases hvw : v = w
  · simp [hvw]
  apply hu
  rw [← oneSkeleton_boundary_eq P hp hd]
  exact ⟨hvw, _, (mem_boundaryFacets P _).mpr ⟨F, rfl⟩, hv, hw⟩

namespace Polar.Chart

variable (D : Chart P d)

/-- Centred vertex vectors in Euclidean coordinates, scaled by the number
of vertices. The same scale is used for every vertex. -/
noncomputable def points (v : VertexType P) : E d :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (D.normal v)

private theorem numbered_radial (hP : 2 ≤ P.dim) (hd : 3 ≤ d) (hp : IsSimplicial P)
    (e : Fin (m + 1) ≃ VertexType P) {u : VertexType P → E d}
    (hu : IsMotion (polytopeGraph P) D.points u) :
    ∃ t, ∀ v, ⟪D.points v, u v - t⟫ = 0 := by
  let Q : GeomHPolytope (Fin (m + 1)) d := ⟨fun i => D.normal (e i), fun _ => 1⟩
  have hc : Q.carrier = D.body := by
    ext x
    rw [GeomHPolytope.mem_carrier_iff]
    change (∀ i, D.normal (e i) ⬝ᵥ x ≤ 1) ↔ ∀ v, D.normal v ⬝ᵥ x ≤ 1
    refine ⟨?_, fun h i => h (e i)⟩
    intro h v
    obtain ⟨i, rfl⟩ := e.surjective v
    exact h i
  have hs (s : Finset (Fin (m + 1))) :
      Q.faceSet s = D.sectionSet (s.map e.toEmbedding) := by
    ext x
    rw [GeomHPolytope.mem_faceSet_iff, hc]
    change (_ ∧ _) ↔ x ∈ D.body ∧ ∀ v ∈ s.map e.toEmbedding, D.normal v ⬝ᵥ x = 1
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
      exact h i hi
    · intro h i hi
      exact h (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  have hQ : Q.IsCompactSimpleHPolytope := by
    refine ⟨hc.symm ▸ D.isBounded, ⟨0, ?_⟩, ?_, ?_⟩
    · rw [GeomHPolytope.mem_strictInterior_iff]
      intro i
      simp [Q]
    · intro i
      obtain ⟨x, hx, hw⟩ := D.irredundant (by omega) (e i)
      refine ⟨x, hc.symm ▸ hx, ?_⟩
      ext j
      rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
      exact (hw (e j)).trans e.injective.eq_iff
    · intro s h
      rw [hs] at h
      let f : s → (s.map e.toEmbedding) :=
        fun i => ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
      have hf : Function.Injective f := by
        intro i j he
        exact Subtype.ext (e.injective (congrArg Subtype.val he))
      exact (D.geomSimple (by omega) hp _ h).comp f hf
  let T := toSimplePolytopeType Q hQ
  let h := toSimplePolytopeSupport Q hQ
  have he (i) : T.normals i = h i • D.points (e i) := by
    unfold T h
    rw [toSimplePolytopeType_normals, toSimplePolytopeSupport_apply]
    change _ = (_ * (1 : ℝ)) • _
    rw [mul_one]
    rfl
  have hm (i j) (hij : ∃ J ∈ T.vertices, ({i, j} : Finset _) ⊆ J) :
      ⟪D.points (e i) - D.points (e j), u (e i) - u (e j)⟫ = 0 := by
    have hσ := (mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices
      Q hQ {i, j}).mpr hij
    rw [GeomHPolytope.mem_geomNerve_iff, hs] at hσ
    obtain ⟨F, hF⟩ := D.facet_containing (by omega) (D.mem_nerve.mpr hσ)
    exact hp.bar_in_facet hP hu F (hF (by simp)) (hF (by simp))
  obtain ⟨t, ht⟩ := radial_translation T (D.points ∘ e) (u ∘ e) hd
    (toSimplePolytopeSupport_mem_cone Q hQ) he hm
  refine ⟨t, ?_⟩
  intro v
  obtain ⟨i, rfl⟩ := e.surjective v
  exact ht i

theorem motion_radial (hP : 2 ≤ P.dim) (hd : 3 ≤ d) (hp : IsSimplicial P)
    {u : VertexType P → E d} (hu : IsMotion (polytopeGraph P) D.points u) :
    ∃ t, ∀ v, ⟪D.points v, u v - t⟫ = 0 := by
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  have hn : 0 < Fintype.card (VertexType P) := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact D.numbered_radial hP hd hp (Fintype.equivFinOfCardEq hm).symm hu

end Polar.Chart

end PolytopeGeometry

end Papers.arxiv_2612_40165
