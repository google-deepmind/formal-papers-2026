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

public import Papers.arxiv_2612_40165.Rigidity.PolarRadial
public import Papers.arxiv_2612_40165.Rigidity.CompleteRigidity

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Rotations on simplices

Once the radial component vanishes, each simplex facet and the origin
give a basis with skew velocity matrix. On a shared ridge the difference
of the two skew maps kills a hyperplane. This makes the maps agree, and
the connected facet graph then gives a single rotation.
-/

open Module
open scoped RealInnerProductSpace

namespace PolytopeGeometry.Polar.Chart

open ConvexPolytope Cubical.Rigidity

variable {n d : ℕ} {P : ConvexPolytope n} (D : Chart P d)

theorem independent_on_face (hp : IsSimplicial P) {S : Set (E n)}
    (hs : P.IsFace S) (hlt : faceDim S < P.dim) :
    LinearIndependent ℝ (fun i : faceVertices P S => D.points i.val) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have hn := D.geomSimple (by omega) hp _ (D.mem_nerve.mp (D.face_mem hs hlt))
  exact hn.map' e.toLinearMap e.ker

private theorem rotation_on_facet (hp : IsSimplicial P) (hP : P.dim = d) (hd : 3 ≤ d)
    {u : VertexType P → E d} (hu : IsMotion (polytopeGraph P) D.points u)
    (hz : ∀ v, ⟪D.points v, u v⟫ = 0) (F : FacetType P) :
    ∃ A : E d →ₗ[ℝ] E d, IsSkew A ∧ ∀ v : VertexType P, v.val ∈ F.val.val →
      u v = A (D.points v) := by
  let s := faceVertices P F.val.val
  let q (i : s) := D.points i.val
  have hF := F.property
  have hq : LinearIndependent ℝ q := D.independent_on_face hp F.val.property (by omega)
  have hc : Fintype.card s = finrank ℝ (E d) := by
    rw [Fintype.card_coe, faceVertices_card P F.val.property,
      (isSimplicial_iff_facet_vertices_card P).mp hp _ F.val.property F.property]
    simp [E, hP]
  let b := basisOfLinearIndependentOfCardEqFinrank' q hq hc
  have hb : (b : s → E d) = q := coe_basisOfLinearIndependentOfCardEqFinrank' q hq hc
  let A := b.constr ℝ (fun i => u i.val)
  have hA (i : s) : A (q i) = u i.val := by
    rw [← hb]
    exact b.constr_basis ℝ _ i
  refine ⟨A, ?_, fun v hv => (hA ⟨v, (mem_faceVertices P _ _).mpr hv⟩).symm⟩
  apply isSkew_of_basis b
  intro i j
  rw [hb, hA, hA]
  have hbar := hp.bar_in_facet (by omega) hu F i.property j.property
  simp only [inner_sub_left, inner_sub_right, hz] at hbar
  change ⟪u i.val, D.points j.val⟫ = -⟪D.points i.val, u j.val⟫
  rw [real_inner_comm]
  linarith

private theorem rotation_agreement (hp : IsSimplicial P) (hP : P.dim = d)
    {u : VertexType P → E d} {A : FacetType P → E d →ₗ[ℝ] E d}
    (hA : ∀ F, IsSkew (A F))
    (hval : ∀ F, ∀ v : VertexType P, v.val ∈ F.val.val → u v = A F (D.points v))
    {F G : FacetType P} (hFG : facetStep P F G) : A F = A G := by
  obtain ⟨R, hR, hRF, hRG, hdR⟩ := hFG
  let q (i : faceVertices P R) := D.points i.val
  have hs : Submodule.span ℝ (Set.range q) ≤ LinearMap.ker (A F - A G) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi := (mem_faceVertices P R i.val).mp i.property
    change (A F - A G) (q i) = 0
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact (hval F i.val (hRF hi)).symm.trans (hval G i.val (hRG hi))
  have hr := Submodule.finrank_mono hs
  have hq : LinearIndependent ℝ q := D.independent_on_face hp hR (by omega)
  rw [finrank_span_eq_card hq, Fintype.card_coe,
    simplicial_ridge_vertices_card P hp hR F hRF] at hr
  apply sub_eq_zero.mp
  apply Cubical.Pinning.skew_eq_zero_of_large_kernel _ ((hA F).sub (hA G))
  rw [show finrank ℝ (E d) = d by simp [E]]
  omega

/-- Dehn–Whiteley in intrinsic coordinates after centring and scaling. -/
theorem points_rigid (hp : IsSimplicial P) (hP : P.dim = d) (hd : 3 ≤ d) :
    IsRigid (polytopeGraph P) D.points := by
  intro u hu
  obtain ⟨t, ht⟩ := D.motion_radial (by omega) hd hp hu
  choose A hA hval using D.rotation_on_facet hp hP hd (hu.sub_const t) ht
  have hall (F G : FacetType P) : A F = A G := by
    have h := facetStep_connected P (by omega) F G
    induction h with
    | refl => rfl
    | tail _ hfg ih => exact ih.trans (D.rotation_agreement hp hP hA hval hfg)
  obtain ⟨w, hw⟩ := P.vertices_nonempty
  obtain ⟨F, _⟩ := vertex_in_facet P (by omega) ⟨w, hw⟩
  refine ⟨t, A F, hA F, ?_⟩
  intro v
  obtain ⟨G, hv⟩ := vertex_in_facet P (by omega) v
  rw [hall F G, add_comm]
  exact sub_eq_iff_eq_add.mp (hval G v hv)

end PolytopeGeometry.Polar.Chart

end Papers.arxiv_2612_40165
