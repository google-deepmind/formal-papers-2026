/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.Prisms
public import Papers.HeineShephard.Five.FixedVariation

/-!
# Facet normals of a prism

At a point belonging to just one supporting hyperplane, every
tangential direction is feasible for small positive times. Replacing
the remaining coordinates of these nearby points by those of the
starting point shows that the projected direction is also tangential.
Consequently replacing a body by the product of its projections does
not change its support in any facet normal of the prism.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarExtrusion BodySupport Set MeasureTheory Filter
open scoped Pointwise Topology

variable {m d : ℕ} {R : Body d} {B : ConvexBody Plane} {C : Body m}

private theorem tangent (D : Frame R) (i : Fin D.facets.count) :
    ∃ z ∈ R, D.facets.normal i z = support R (D.facets.normal i) ∧
      ∀ w : Space d, D.facets.normal i w = 0 → ∀ᶠ t : ℝ in 𝓝 0, z + t • w ∈ R := by
  let u := D.facets.normal
  have he (x : Space d) : x ∈ R ↔ ∀ j, u j x ≤ support R (u j) := by
    have hh := D.facets.body_eq (fun _ => 1) (fun _ => zero_lt_one)
    rw [Fin.sum_univ_one, one_smul] at hh
    change x ∈ (R : Set (Space d)) ↔ _
    have h := Set.ext_iff.mp hh x
    simp only [Set.mem_ofPred, Fin.sum_univ_one, one_mul] at h
    exact h
  obtain ⟨z, hz, hz'⟩ := D.facets.strict_face_point i
  simp only [Fin.sum_univ_one] at hz hz'
  have h₀ : u i z = support R (u i) := hz
  have h₁ (j) (hj : j ≠ i) : u j z < support R (u j) := hz' j hj
  have hh (w : Space d) (hw : u i w = 0) : ∀ᶠ t : ℝ in 𝓝 0, z + t • w ∈ R := by
    simp_rw [he]
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · subst j
      exact Eventually.of_forall fun t => by rw [map_add, map_smul, hw, smul_zero, add_zero, h₀]
    · have hcont : Continuous fun t : ℝ => u j (z + t • w) := by fun_prop
      have hlt : u j (z + (0 : ℝ) • w) < support R (u j) := by
        simpa only [zero_smul, add_zero] using h₁ j hj
      exact ((hcont.tendsto 0).eventually (gt_mem_nhds hlt)).mono fun _ ht => ht.le
  exact ⟨z, by simpa using (hh 0 (map_zero _)).self_of_nhds, h₀, hh⟩

/-- Keep only the first two coordinates. -/
def cut (m : ℕ) : Space (m + 2) →L[ℝ] Space (m + 2) :=
  (split m).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℝ Plane (Space m)).comp (front m))

theorem cut_eq (x : Space (m + 2)) : cut m x = join (front m x) 0 := rfl

theorem cut_cut (x : Space (m + 2)) : cut m (cut m x) = cut m x := by
  rw [cut_eq, cut_eq, front_join]

private theorem tangent_le (D : Frame (prism B C)) (i : Fin D.facets.count)
    (w : Space (m + 2)) (hw : D.facets.normal i w = 0) :
    D.facets.normal i (cut m w) ≤ 0 := by
  let u := D.facets.normal i
  obtain ⟨z, hz, hd, hz'⟩ := tangent D i
  obtain ⟨t, ht, hm⟩ := (hz' w hw).exists_gt
  have hv : z + t • cut m w ∈ prism B C := by
    apply mem_prism.mpr
    rw [map_add, map_smul, map_add, map_smul, cut_eq, front_join, back_join, smul_zero, add_zero]
    rw [mem_prism, map_add, map_smul] at hm
    exact ⟨hm.1, (mem_prism.mp hz).2⟩
  change u z = support (prism B C) u at hd
  have he := le_support _ u hv
  rw [map_add, map_smul, smul_eq_mul, hd, add_le_iff_nonpos_right] at he
  exact nonpos_of_mul_nonpos_right he ht

private theorem tangent_cut (D : Frame (prism B C)) (i : Fin D.facets.count)
    (w : Space (m + 2)) (hw : D.facets.normal i w = 0) :
    D.facets.normal i (cut m w) = 0 := by
  have hh := tangent_le D i (-w) (by rw [map_neg, hw, neg_zero])
  rw [map_neg, map_neg, neg_nonpos] at hh
  exact le_antisymm (tangent_le D i w hw) hh

private theorem dichotomy (D : Frame (prism B C)) (i : Fin D.facets.count)
    (x : Space (m + 2)) :
    D.facets.normal i (cut m x) = 0 ∨ D.facets.normal i (cut m x) = D.facets.normal i x := by
  let u := D.facets.normal i
  have he := tangent_cut D i (u x • cut m x - u (cut m x) • x)
    (by change u _ = 0; rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
  change u (cut m (u x • cut m x - u (cut m x) • x)) = 0 at he
  rw [map_sub, map_smul, map_smul, cut_cut, map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ← sub_mul, mul_eq_zero, sub_eq_zero] at he
  exact he.symm.imp_right Eq.symm

/-- The product of the projections of a body onto the two factors. -/
def box (X : Body (m + 2)) : Body (m + 2) :=
  prism (mapBody (front m) X) (mapBody (back m) X)

theorem support_box (D : Frame (prism B C)) (i : Fin D.facets.count)
    (X : Body (m + 2)) : support (box X) (D.facets.normal i) = support X (D.facets.normal i) := by
  let u := D.facets.normal i
  refine le_antisymm (support_le _ _ fun z hz => ?_) (support_le _ _ fun x hx =>
    le_support _ u (mem_prism.mpr ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩))
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := mem_prism.mp hz
  have he : z = y + cut m (x - y) := by
    apply (split m).injective
    refine Prod.ext ?_ ?_
    · change front m z = front m _
      rw [map_add, cut_eq, front_join, map_sub, hx', add_sub_cancel]
    · change back m z = back m (y + cut m (x - y))
      rw [map_add, cut_eq, back_join, add_zero, hy']
  have hh := dichotomy D i (x - y)
  rw [he, map_add]
  rcases hh with hh | hh
  · rw [hh, add_zero]
    exact le_support _ u hy
  · rw [hh, map_sub, add_sub_cancel]
    exact le_support _ u hx

/-- The first variation at a prism depends only on the two projections. -/
theorem mixed_box (hf : PolytopeGeometry.IsFiniteHull (prism B C : Set (Space (m + 2))))
    (hi : 0 ∈ interior (prism B C : Set (Space (m + 2)))) (X : Body (m + 2)) :
    mixedVolume volume (Fin.cons X (fun _ : Fin (m + 1) => prism B C)) =
      mixedVolume volume (Fin.cons (box X) (fun _ : Fin (m + 1) => prism B C)) := by
  obtain ⟨D⟩ := frame_exists hf hi
  rw [D.variation hi _ (fun _ => IsSummand.self _), D.variation hi _ (fun _ => IsSummand.self _)]
  simp only [support_box]

end Papers.HeineShephard.Comparison.Sharp

end
