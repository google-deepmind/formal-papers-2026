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

public import Papers.arxiv_2612_40165.Rigidity.PolarRotation

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The Dehn–Whiteley theorem at the given realization

The generic argument for the cubical edge bound uses the cycle theorem
in `Rigidity.Fogelsanger`. Here we also verify the stronger cited input
of §2, which concerns the original vertex positions themselves.
-/

open Module
open scoped RealInnerProductSpace

namespace PolytopeGeometry

open ConvexPolytope Cubical.Rigidity

variable {n : ℕ} {P : ConvexPolytope n}

/-- Theorem 2.1. Infinitesimal rigidity of a simplicial convex polytope
in its own dimension at the placement given by its vertices. -/
theorem IsSimplicial.dehn_whiteley (hp : IsSimplicial P) (hP : P.dim = n)
    (hd : 3 ≤ n) : IsRigid (polytopeGraph P) (fun v => v.val) := by
  have htop : vectorSpan ℝ (P.vertices : Set (E n)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← dim_eq_vertices_span, hP]
    simp [E]
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let D : Polar.Chart P n :=
    ⟨e.toLinearMap, e.symm.toLinearMap, fun v _ => e.symm_apply_apply v,
      fun x => e.apply_symm_apply x, fun _ => by simp [htop]⟩
  let c : ℝ := Fintype.card (VertexType P)
  let s := ∑ w : VertexType P, w.val
  have he (v : VertexType P) : D.points v = c • v.val - s := D.lift_normal v
  intro u hu
  have hm : IsMotion (polytopeGraph P) D.points u := by
    intro v w hvw
    rw [he, he, sub_sub_sub_cancel_right, ← smul_sub, real_inner_smul_left,
      hu v w hvw, mul_zero]
  obtain ⟨t, A, hA, ht⟩ := D.points_rigid hp hP hd u hm
  refine ⟨t - A s, c • A, ?_, ?_⟩
  · intro x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hA, mul_neg]
  · intro v
    rw [ht, he, map_sub, map_smul, LinearMap.smul_apply]
    abel

/-- The paragraph following Theorem 2.1. Pinning the vertices of any
single facet makes the infinitesimal motion vanish. -/
theorem IsSimplicial.dehn_whiteley_pinned (hp : IsSimplicial P) (hP : P.dim = n)
    (hd : 3 ≤ n) {u : VertexType P → E n}
    (hu : IsMotion (polytopeGraph P) (fun v => v.val) u)
    (F : FacetType P) (hpin : ∀ v : VertexType P, v.val ∈ F.val.val → u v = 0) :
    ∀ v, u v = 0 := by
  obtain ⟨t, A, hA, ht⟩ := hp.dehn_whiteley hP hd u hu
  let Q := facePolytope P F.val.property
  obtain ⟨w, hw⟩ := Q.vertices_nonempty
  have : Nonempty (VertexType Q) := ⟨⟨w, hw⟩⟩
  have hi : AffineIndependent ℝ (fun i : VertexType Q => i.val) :=
    hp _ F.val.property F.property
  have hc : finrank ℝ (E n) ≤ Fintype.card (VertexType Q) := by
    have hc' : Q.vertices.card = n :=
      ((isSimplicial_iff_facet_vertices_card P).mp hp _ F.val.property F.property).trans hP
    simp [VertexType, hc', E]
  have hz (i : VertexType Q) : t + A i.val = 0 := by
    classical
    obtain ⟨hv, hvF⟩ := Finset.mem_filter.mp i.property
    exact (ht ⟨i.val, hv⟩).symm.trans (hpin _ hvF)
  have he := Cubical.Pinning.rigid_motion_pinned_on_affine_independent
    A t _ hA hi hc hz
  exact fun v => (ht v).trans (he.2.2 _)

end PolytopeGeometry

end Papers.arxiv_2612_40165
