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

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.HeineShephard.VolumePolynomial.HigherLiftSupport
public import Papers.HeineShephard.VolumePolynomial.AxisSimplexVolume

/-!
# Projection onto the plane of an inscribed triangle

We use a coordinate minor for twice the area of a projected triangle.
A minor at least r² gives a planar projection with coordinate errors
at most six times the volume divided by r². If no such minor exists,
the body lies within r of its projection onto a line. The proof also
covers bodies of zero volume.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials VolumePolynomials.SimplexCoordinates Module

variable {K : Body 3} {x y z : Space 3} {i j : Fin 3}

private def minor (x y : Space 3) (i j : Fin 3) := x i * y j - y i * x j

private def triple (x y z : Space 3) (i j k : Fin 3) :=
  minor x y i j * z k - minor z y i j * x k - minor x z i j * y k

private def columns (x y z : Space 3) : Space 3 →L[ℝ] Space 3 where
  toFun t := t 0 • x + t 1 • y + t 2 • z
  map_add' v w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' a v := by simp [mul_smul, smul_add]
  cont := by fun_prop

private theorem tetrahedron (hK : 0 ∈ K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    |triple x y z 0 1 2| ≤ 6 * bodyVolume K := by
  have hs : mapBody (columns x y z) (body 3) ≤ K := by
    change columns x y z '' simplex 3 ⊆ (K : Set (Space 3))
    rw [Set.image_subset_iff, simplex_eq_convexHull]
    apply convexHull_min _ (K.convex.linear_preimage (columns x y z).toLinearMap)
    rintro _ ⟨k, rfl⟩
    change columns x y z (vertex 3 k) ∈ K
    cases k using Fin.cases with
    | zero => simpa [vertex] using hK
    | succ k =>
      simp only [vertex, Fin.cons_succ]
      fin_cases k <;> simp [columns, hx, hy, hz]
  have he : LinearMap.det (columns x y z).toLinearMap = triple x y z 0 1 2 := by
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
    simp [LinearMap.toMatrix'_apply, columns, triple, minor]
    ring
  have h := bodyVolume_mono hs
  rw [bodyVolume_map, AxisSimplex.simplex_volume, he] at h
  norm_num [Nat.factorial] at h
  linarith

open scoped Matrix in
/-- The Euclidean height estimate of §5.6. For an inscribed triangle of
positive area (half the norm of the cross product), the distance to its plane
is at most three times the volume of the body divided by the area. -/
theorem triangle_height {p : Space 3} (hp : p ∈ K) (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) :
    let a := ‖WithLp.toLp 2 ((x - p) ⨯₃ (y - p))‖ / 2
    0 < a → ∃ q ∈ affineSpan ℝ ({p, x, y} : Set (Space 3)),
      dist (WithLp.toLp 2 z) (WithLp.toLp 2 q) ≤ 3 * bodyVolume K / a := by
  intro a ha
  let n := (x - p) ⨯₃ (y - p)
  let r := ‖WithLp.toLp 2 n‖
  have hr : 0 < r := by change 0 < r / 2 at ha; linarith
  have hn : n ⬝ᵥ n = r ^ 2 := by
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, r] using
      real_inner_self_eq_norm_sq (WithLp.toLp 2 n)
  have ht {u} (hu : u ∈ K) : u - p ∈ translateBody (-p) K := by
    rwa [mem_translateBody, sub_neg_eq_add, sub_add_cancel]
  have hv : |(z - p) ⬝ᵥ n| ≤ 6 * bodyVolume K := by
    have hh := tetrahedron (zero_mem_translateBody_neg hp) (ht hx) (ht hy) (ht hz)
    rw [bodyVolume_translate] at hh
    convert hh using 2
    rw [Matrix.vec3_dotProduct, show n = _ from cross_apply (x - p) (y - p)]
    simp [triple, minor]
    ring
  let H := affineSpan ℝ ({p, x, y} : Set (Space 3))
  let v := (r ^ 2)⁻¹ • (n ⨯₃ ((z - p) ⨯₃ n))
  have hP : p ∈ H := subset_affineSpan ℝ _ (by simp)
  have hQ : v ∈ H.direction := by
    have hX : x - p ∈ H.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hP
    have hY : y - p ∈ H.direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hP
    apply Submodule.smul_mem
    change (x - p) ⨯₃ (y - p) ⨯₃ ((z - p) ⨯₃ n) ∈ H.direction
    rw [cross_cross_eq_smul_sub_smul]
    exact H.direction.sub_mem (H.direction.smul_mem _ hY) (H.direction.smul_mem _ hX)
  have he : z - (v + p) = ((z - p) ⬝ᵥ n / r ^ 2) • n := by
    unfold v
    rw [cross_cross_eq_smul_sub_smul', hn, smul_sub,
      inv_smul_smul₀ (pow_ne_zero 2 hr.ne'), smul_smul, ← div_eq_inv_mul]
    abel
  refine ⟨v + p, AffineSubspace.vadd_mem_of_mem_direction hQ hP, ?_⟩
  rw [dist_eq_norm, ← WithLp.toLp_sub, he, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (sq_pos_of_pos hr)]
  change |(z - p) ⬝ᵥ n| / r ^ 2 * r ≤ 3 * bodyVolume K / (r / 2)
  field_simp
  linarith

private theorem triple_bound (hK : 0 ∈ K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (i j k : Fin 3) : |triple x y z i j k| ≤ 6 * bodyVolume K := by
  have h := tetrahedron hK hx hy hz
  have hb : 0 ≤ 6 * bodyVolume K := by exact mul_nonneg (by norm_num) (bodyVolume_nonneg _)
  have he : triple x y z i j k = triple x y z 0 1 2 ∨
      triple x y z i j k = -triple x y z 0 1 2 ∨ triple x y z i j k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> unfold triple minor <;>
      first | left; ring1! | right; left; ring1! | right; right; ring1!
  rcases he with h' | h' | h' <;> rw [h']
  · exact h
  · rwa [abs_neg]
  · rwa [abs_zero]

private def plane (x y : Space 3) (i j : Fin 3) : Space 3 →L[ℝ] Space 3 where
  toFun z := (minor z y i j / minor x y i j) • x + (minor x z i j / minor x y i j) • y
  map_add' v w := by ext k; simp [minor]; ring
  map_smul' r v := by ext k; simp [minor]; ring
  cont := by unfold minor; fun_prop

private theorem plane_bound (hK : 0 ∈ K) (hx : x ∈ K) (hy : y ∈ K) {r : ℝ} (hr : 0 < r)
    (hm : r ^ 2 ≤ |minor x y i j|) (hz : z ∈ K) (k : Fin 3) :
    |z k - plane x y i j z k| ≤ 6 * bodyVolume K / r ^ 2 := by
  have hne : minor x y i j ≠ 0 := abs_pos.mp ((sq_pos_of_pos hr).trans_le hm)
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  refine (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans ?_
  have he : (z k - plane x y i j z k) * minor x y i j = triple x y z i j k := by
    simp [plane, triple]
    field_simp
    ring
  rw [← abs_mul, he]
  exact triple_bound hK hx hy hz i j k

private def line (x : Space 3) (i : Fin 3) : Space 3 →L[ℝ] Space 3 where
  toFun z := (z i / x i) • x
  map_add' v w := by simp [add_div, add_smul]
  map_smul' r v := by simp [mul_div_assoc, mul_smul]
  cont := by fun_prop

private theorem line_bound {r : ℝ} (hr : 0 < r)
    (hx : r ≤ |x i|) (hm : |minor x z i j| ≤ r ^ 2) :
    |z j - line x i z j| ≤ r := by
  have hne := abs_pos.mp (hr.trans_le hx)
  apply le_of_mul_le_mul_left _ (hr.trans_le hx)
  have he : x i * (z j - line x i z j) = minor x z i j := by
    simp [line, minor]
    field_simp
  rw [← abs_mul, he]
  exact hm.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hx hr.le)

private theorem projected_dimension (hK : 0 ∈ K) (f : Space 3 →L[ℝ] Space 3)
    (S : Finset (Space 3)) (hf : ∀ v, f v ∈ Submodule.span ℝ (S : Set (Space 3))) :
    affineDimension (mapBody f K) ≤ S.card := by
  have h0 : 0 ∈ mapBody f K := ⟨0, hK, map_zero _⟩
  rw [HigherLift.affineDimension_eq_linearHull _ h0]
  have hle : linearHull (mapBody f K) ≤ Submodule.span ℝ (S : Set (Space 3)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    exact hf v
  exact (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card S)

/-- Either the body lies within r of a linear projection of affine dimension
at most one, or a planar projection achieves the volume bound. -/
theorem triangle_projection (hK : 0 ∈ K) {r : ℝ} (hr : 0 < r) :
    (∃ f : Space 3 →L[ℝ] Space 3, affineDimension (mapBody f K) ≤ 1 ∧
      ∀ z ∈ K, ∀ k, |z k - f z k| ≤ r) ∨
    (∃ f : Space 3 →L[ℝ] Space 3, affineDimension (mapBody f K) ≤ 2 ∧
      ∀ z ∈ K, ∀ k, |z k - f z k| ≤ 6 * bodyVolume K / r ^ 2) := by
  classical
  by_cases h : ∃ x ∈ K, ∃ y ∈ K, ∃ i j, r ^ 2 ≤ |minor x y i j|
  · obtain ⟨x, hx, y, hy, i, j, hm⟩ := h
    refine Or.inr ⟨plane x y i j, ?_, fun _ hz => plane_bound hK hx hy hr hm hz⟩
    refine (projected_dimension hK _ {x, y} ?_).trans
      ((Finset.card_insert_le _ _).trans (by simp))
    intro v
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  left
  push Not at h
  by_cases hx : ∃ x ∈ K, ∃ i, r ≤ |x i|
  · obtain ⟨x, hx, i, hi⟩ := hx
    refine ⟨line x i, ?_, fun z hz j => line_bound hr hi (h _ hx _ hz i j).le⟩
    refine (projected_dimension hK _ {x} ?_).trans (by simp)
    exact fun _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  push Not at hx
  refine ⟨0, (projected_dimension hK _ ∅ (fun _ => by simp)).trans (by simp), ?_⟩
  exact fun z hz k => by simpa using (hx z hz k).le

end Papers.HeineShephard.Comparison

end
