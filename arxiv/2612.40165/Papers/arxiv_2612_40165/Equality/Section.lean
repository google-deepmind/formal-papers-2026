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

public import Papers.arxiv_2612_40165.Equality.FixedSides
public import Papers.arxiv_2612_40165.Equality.BoundaryIso

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The hyperplane through a missing boundary

A linear functional is chosen constant on the base and the `k`
neighbours but nonconstant on the affine span of the polytope.
Planarity propagates this identity to all labels. The supporting
coordinate argument then identifies the entire flat section.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n}

theorem vectorSpan_le_ker_of_constant {S : Set (E n)} {x : E n} (hx : x ∈ S)
    (f : E n →L[ℝ] ℝ) (hf : ∀ y ∈ S, f y = f x) :
    vectorSpan ℝ S ≤ LinearMap.ker f.toLinearMap := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, hy, rfl⟩
  apply LinearMap.mem_ker.mpr
  change f (y - x) = 0
  rw [map_sub, hf y hy, sub_self]

theorem exists_flat_functional {x : E n} (hx : x ∈ P.toSet)
    (a : Fin k → E n) (ha : ∀ i, a i ∈ P.toSet) (hk : k < P.dim) :
    ∃ f : E n →L[ℝ] ℝ, (∀ i, f (a i) = f x) ∧ ∃ y ∈ P.toSet, f y ≠ f x := by
  let W := vectorSpan ℝ P.toSet
  let d (i : Fin k) : W := ⟨a i - x, vsub_mem_vectorSpan ℝ (ha i) hx⟩
  let U := Submodule.span ℝ (Set.range d)
  have hdim : Module.finrank ℝ U ≤ k :=
    (finrank_range_le_card (R := ℝ) d).trans_eq (Fintype.card_fin _)
  have hlt : U < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he, finrank_top] at hdim
    exact hk.not_ge hdim
  obtain ⟨g, hg, hu⟩ := U.exists_le_ker_of_lt_top hlt
  obtain ⟨l, hl⟩ := g.exists_extend
  let f := l.toContinuousLinearMap
  have he (z : W) : f z.val = g z := LinearMap.congr_fun hl z
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hzero : g (d i) = 0 := LinearMap.mem_ker.mp (hu
      (Submodule.subset_span (Set.mem_range_self i)))
    rw [← he] at hzero
    change f (a i - x) = 0 at hzero
    rwa [map_sub, sub_eq_zero] at hzero
  · by_contra! h
    have hh := vectorSpan_le_ker_of_constant hx f h
    exact hg (LinearMap.ext fun z => (he z).symm.trans (LinearMap.mem_ker.mp (hh z.property)))

theorem flat_dim_lt {S : Set (E n)} (hsub : S ⊆ P.toSet) {x : E n} (hx : x ∈ S)
    (f : E n →L[ℝ] ℝ) (hf : ∀ y ∈ S, f y = f x)
    (hn : ∃ y ∈ P.toSet, f y ≠ f x) : faceDim S < P.dim := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (vectorSpan_mono ℝ hsub) ?_
  intro he
  have h := vectorSpan_le_ker_of_constant hx f hf
  rw [he] at h
  obtain ⟨y, hy, hne⟩ := hn
  have hz : f (y - x) = 0 := LinearMap.mem_ker.mp (h (vsub_mem_vectorSpan ℝ hy (hsub hx)))
  exact hne (sub_eq_zero.mp ((map_sub f y x).symm.trans hz))

/-- One oriented hyperplane. Reversing the orientation exchanges the two pieces. -/
structure CutPlane (n : ℕ) where
  /-- A continuous linear functional defining the cut. -/
  f : E n →L[ℝ] ℝ
  /-- The level of the cutting plane. -/
  c : ℝ

namespace CutPlane

/-- Reverse the orientation of a cutting plane. -/
def flip (H : CutPlane n) : CutPlane n := ⟨-H.f, -H.c⟩

@[simp] theorem flip_flip (H : CutPlane n) : H.flip.flip = H := by simp [flip]
@[simp] theorem flip_f (H : CutPlane n) (x : E n) : H.flip.f x = -H.f x := rfl
@[simp] theorem flip_c (H : CutPlane n) : H.flip.c = -H.c := rfl

/-- The closed halfspace on the nonpositive side of the chosen level. -/
def half (H : CutPlane n) : Set (E n) := {x | H.f x ≤ H.c}

@[simp] theorem mem_half (H : CutPlane n) (x : E n) : x ∈ H.half ↔ H.f x ≤ H.c := Iff.rfl

theorem convex_half (H : CutPlane n) : Convex ℝ H.half :=
  convex_halfSpace_le H.f.isLinear H.c

end CutPlane

namespace CubeFrame

variable {B : CubeFrame n k}

/-- The exact equality between the section and the prescribed convex hull. -/
structure Section (P : ConvexPolytope n) (B : CubeFrame n k) (H : CutPlane n) : Prop where
  /-- The labelled sides are faces of the ambient polytope. -/
  boundary : B.IsBoundary P
  /-- The section has the dimension of the labelled cube. -/
  dim : faceDim B.body = k
  /-- The section has codimension one. -/
  codim : k + 1 = P.dim
  /-- The whole level set in the polytope is exactly the prescribed convex hull. -/
  eq : ∀ x ∈ P.toSet, x ∈ B.body ↔ H.f x = H.c

theorem IsBoundary.flat_section (h : B.IsBoundary P) (hk : 3 ≤ k) (hd : k + 1 = P.dim) :
    ∃ H, Section P B H := by
  obtain ⟨f, hf, hn⟩ := exists_flat_functional (h.in_polytope ∅)
    (fun i : Fin k => B.x {i}) (fun i => h.in_polytope _) (by omega)
  let H : CutPlane n := ⟨f, f (B.x ∅)⟩
  let S := P.toSet ∩ {y | f y = f (B.x ∅)}
  have hm (s : Label k) : B.x s ∈ S := ⟨h.in_polytope _, h.constant_on_labels hk f hf s⟩
  have hsub : S ⊆ P.toSet := Set.inter_subset_left
  have hlt := flat_dim_lt hsub (hm ∅) f (fun _ hy => hy.2) hn
  have he : faceDim S = k := le_antisymm (by omega) (h.dim_lower hm)
  have heq : S = B.body := by
    refine Set.Subset.antisymm (h.section_subset hm hsub he) ?_
    apply convexHull_min _ ((convex_convexHull ℝ _).inter (convex_hyperplane f.isLinear _))
    intro y hy
    obtain ⟨s, rfl⟩ := (B.mem_points _).mp hy
    exact hm s
  refine ⟨H, h, heq ▸ he, hd, ?_⟩
  intro y hy
  rw [← heq]
  exact ⟨fun hz => hz.2, fun hz => ⟨hy, hz⟩⟩

variable {H : CutPlane n}

theorem Section.flip (h : Section P B H) : Section P B H.flip :=
  ⟨h.boundary, h.dim, h.codim, fun x hx => by simp [h.eq x hx]⟩

theorem Section.on_body (h : Section P B H) {x : E n} (hx : x ∈ B.body) : H.f x = H.c :=
  (h.eq _ (h.boundary.body_subset hx)).mp hx

theorem Section.not_supporting (h : Section P B H) (hm : B.Missing P) :
    ∃ x ∈ P.vertices, H.c < H.f x := by
  by_contra! hle
  have hsub : P.toSet ⊆ H.half := convexHull_min (fun x hx => hle x hx) H.convex_half
  have hv := B.mem_body ∅
  have he := h.on_body hv
  apply hm.2
  exact ⟨face_of_functional hv h.boundary.body_subset H.f
    (fun y hy => (show H.f y ≤ H.c from hsub hy).trans_eq he.symm)
    (fun y hy => (h.eq y hy).trans (by rw [he])), h.dim⟩

end CubeFrame
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
