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

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.HeineShephard.Five.Identity
public import Papers.HeineShephard.Five.FaceUnits

/-!
# Comparison in the Euclidean units of §5.1

Orthogonal projection identifies each test face with a translate
in the fixed parallel space. The change to coordinate charts is
independent of the test, so the same number of normals suffices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open BodySupport

variable {Q : Fan d}

/-- Equip the coordinate space with its Euclidean metric. -/
def toEuclidean (d : ℕ) : Space d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Space d)).symm.toContinuousLinearEquiv

/-- Euclidean length of a supporting covector, using the dual inner product. -/
def normalLength (u : Normal d) : ℝ :=
  ‖u.comp (toEuclidean d).symm.toContinuousLinearMap‖

namespace Fan.Face

/-- The subspace parallel to the face, with its Euclidean inner product. -/
def parallelSpace (F : Q.Face) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  F.directions.map (toEuclidean d).toLinearEquiv.toLinearMap

/-- Orthogonal projection to the parallel space of the reference face. -/
def projection (F : Q.Face) : Space d →L[ℝ] F.parallelSpace :=
  F.parallelSpace.orthogonalProjectionOnto.comp (toEuclidean d).toContinuousLinearMap

/-- The intrinsic face measure in (5.1). On a translate of the parallel
space the projection acts by translation. -/
def intrinsicVolume (F : Q.Face) (P : Body d) : ℝ :=
  volume.real (F.projected F.projection P : Set F.parallelSpace)

theorem projection_eq (F : Q.Face) {x : Space d} (hx : x ∈ F.directions) :
    (F.projection x).val = toEuclidean d x := by
  let v : F.parallelSpace := ⟨toEuclidean d x, x, hx, rfl⟩
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v)

theorem intrinsic_factor (F : Q.Face) :
    ∃ r : ℝ, 0 < r ∧ ∀ P : Body d, Q.IsTest P → F.intrinsicVolume P = r * F.faceVolume P := by
  refine projected_volume (T := F.projection) volume ?_
    ((toEuclidean d).toLinearEquiv.finrank_map_eq F.directions).symm
  intro x hx y hy he
  exact (toEuclidean d).injective ((F.projection_eq hx).symm.trans
    ((congrArg Subtype.val he).trans (F.projection_eq hy)))

end Fan.Face

/-- The right hand side of (5.1) with intrinsic face measures. -/
def intrinsicSum (K : Fin n → Body d) (A : Atoms Q n) (x : Fin n → ℝ) (P : Body d) : ℝ :=
  ∑ F : Q.Face, ∑ α : MultiIndex n (F.j - 1),
    weight x α * F.intrinsicVolume P * ∑ i, supportGap (weightedSum K x) P (A F α i)

/-- The positive change of face units is absorbed in all normals of a
cone with one factor, simultaneously for every test and every x. -/
theorem Fan.euclidean_comparison (Q : Fan d) (hd : 0 < d) (K : Fin n → Body d) :
    ∃ A : Atoms Q n, InCones Q A ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
        bodyVolume (weightedSum K x) - bodyVolume P = intrinsicSum K A x P := by
  choose r hr hh using fun F : Q.Face => F.intrinsic_factor
  obtain ⟨A, ha, he⟩ := Q.hasComparison hd K
  refine ⟨fun F α i => (r F)⁻¹ • A F α i,
    fun F α i => F.smul_mem (ha F α i) (inv_pos.mpr (hr F)).le, ?_⟩
  intro x hx P hp
  have h := he x hx P hp
  rw [coefficientMap_realizes K x hx] at h
  refine h.trans ?_
  unfold comparisonSum intrinsicSum
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [hh F P hp, supportGap_smul _ _ _ (inv_pos.mpr (hr F)).le, ← Finset.mul_sum]
  have hpos := hr F
  field_simp

theorem normalLength_le {Y P : Body d}
    (hu : ∀ y ∈ Y, ∀ z, ‖toEuclidean d z‖ ≤ 1 → y + z ∈ P) (u : Normal d) :
    normalLength u ≤ -supportGap Y P u := by
  obtain ⟨y, hy, he⟩ := exists_support Y u
  have hb (z) (hz : ‖toEuclidean d z‖ ≤ 1) : u z ≤ -supportGap Y P u := by
    have hh := le_support P u (hu y hy z hz)
    rw [map_add, he] at hh
    unfold supportGap
    linarith
  have hn := hb 0 (by simp)
  rw [map_zero] at hn
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hn ?_
  intro v hv
  rw [Real.norm_eq_abs, ContinuousLinearMap.comp_apply, abs_le]
  have h : ‖toEuclidean d ((toEuclidean d).symm v)‖ ≤ 1 := by simp [hv]
  have hh := hb (-((toEuclidean d).symm v)) (by simpa only [map_neg, norm_neg] using h)
  rw [map_neg] at hh
  exact ⟨neg_le.mp hh, hb _ h⟩

/-- The weighted sum of lengths at the end of the proof of Lemma 5.1. -/
theorem weighted_length_bound {K : Fin n → Body d} {A : Atoms Q n} {P : Body d}
    (h : bodyVolume (weightedSum K 1) - bodyVolume P = intrinsicSum K A 1 P)
    (hu : ∀ y ∈ weightedSum K 1, ∀ z, ‖toEuclidean d z‖ ≤ 1 → y + z ∈ P) :
    (∑ F : Q.Face, ∑ α : MultiIndex n (F.j - 1),
      F.intrinsicVolume P * ∑ i, normalLength (A F α i)) ≤
        bodyVolume P - bodyVolume (weightedSum K 1) := by
  rw [← neg_sub, h]
  simp only [intrinsicSum, weight, Pi.one_apply, one_pow, Finset.prod_const_one, one_mul,
    ← Finset.sum_neg_distrib, ← mul_neg]
  refine Finset.sum_le_sum fun F _ => Finset.sum_le_sum fun α _ => ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => normalLength_le hu _)
    measureReal_nonneg

end Papers.HeineShephard.Comparison

end

end
