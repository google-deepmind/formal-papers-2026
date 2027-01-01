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

public import Papers.HeineShephard.Five.GridSector
public import Papers.HeineShephard.Five.PlanarVolumes
public import Papers.HeineShephard.Five.PrismVariation
public import Papers.HeineShephard.Five.Levels

/-!
# The prisms in Proposition 5.3

The only varying factor is planar. The square-thickened triangles have
the same area, so the contributions from the last d − 2 coordinates
cancel in the difference of the two first variations.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarExtrusion PlanarMixedForm Set MeasureTheory Approximation
open PolytopeGeometry
open scoped Pointwise

variable {m s : ℕ} {h : ℝ}

/-- The fixed factor in the last d − 2 coordinates. -/
def unit (m : ℕ) : Body m := (1 / 2 : ℝ) • coordinateCube m

theorem unit_volume (m : ℕ) : bodyVolume (unit m) = 1 := by
  rw [unit, bodyVolume_smul _ (by norm_num), coordinateCube_volume, ← mul_pow]
  norm_num

theorem unit_interior (m : ℕ) : 0 ∈ interior (unit m : Set (Space m)) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun x hx => ?_⟩
  have hn : ‖x‖ < 1 / 2 := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hx)
  have he (i) : |(2 : ℝ) * x i| ≤ 1 := by
    have hu : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨(2 : ℝ) • x, ⟨fun i => (abs_le.mp (he i)).1, fun i => (abs_le.mp (he i)).2⟩, ?_⟩
  change (1 / 2 : ℝ) • (2 : ℝ) • x = x
  rw [smul_smul]
  norm_num

theorem unit_finite (m : ℕ) : IsFiniteHull (unit m : Set (Space m)) :=
  (coordinateCube_isFiniteHull m).smul _

theorem square_le₀ (h : ℝ) : square ≤ B₀ h :=
  fun x hx => ⟨x, hx, 0, triangle_zero h _, add_zero _⟩

theorem square_le₁ (h : ℝ) : square ≤ B₁ h :=
  fun x hx => ⟨x, hx, 0, triangle_zero h _, add_zero _⟩

theorem square_le_mid (h : ℝ) : square ≤ mid h := by
  intro x hx
  refine ⟨x + x, ⟨x, square_le₀ h hx, x, square_le₁ h hx, rfl⟩, ?_⟩
  change (1 / 2 : ℝ) • (x + x) = x
  rw [← two_smul ℝ, smul_smul]
  norm_num

/-- The prism over the first base. -/
def K₀ (m : ℕ) (h : ℝ) := prism (B₀ h) (unit m)

/-- The prism over the second base. -/
def K₁ (m : ℕ) (h : ℝ) := prism (B₁ h) (unit m)

/-- Minkowski midpoint of the two prisms. -/
def L (m : ℕ) (h : ℝ) := prism (mid h) (unit m)

theorem K₀_finite (m : ℕ) (h : ℝ) : IsFiniteHull (K₀ m h : Set (Space (m + 2))) :=
  prism_finite (square_finite.add (triangle_finite _ _ _)) (unit_finite _)

theorem K₁_finite (m : ℕ) (h : ℝ) : IsFiniteHull (K₁ m h : Set (Space (m + 2))) :=
  prism_finite (square_finite.add (triangle_finite _ _ _)) (unit_finite _)

theorem K₀_interior (m : ℕ) (h : ℝ) : 0 ∈ interior (K₀ m h : Set (Space (m + 2))) :=
  prism_interior (interior_mono (square_le₀ h) square_interior) (unit_interior _)

theorem K₁_interior (m : ℕ) (h : ℝ) : 0 ∈ interior (K₁ m h : Set (Space (m + 2))) :=
  prism_interior (interior_mono (square_le₁ h) square_interior) (unit_interior _)

theorem L_average (m : ℕ) (h : ℝ) : L m h = (1 / 2 : ℝ) • (K₀ m h + K₁ m h) := by
  rw [K₀, K₁, prism_add, prism_smul]
  have he (A : Body m) : (1 / 2 : ℝ) • (A + A) = A := by
    rw [smul_add, ← body_add_smul _ (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  rfl

theorem L_finite (m : ℕ) (h : ℝ) : IsFiniteHull (L m h : Set (Space (m + 2))) := by
  rw [L_average]
  exact ((K₀_finite _ _).add (K₁_finite _ _)).smul _

theorem front_prism (B : ConvexBody Plane) (C : Body m) :
    mapBody (front m) (prism B C) = B := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_prism.mp hy).1
  · intro hx
    obtain ⟨y, hy⟩ := C.nonempty
    exact ⟨join x y, ⟨(x, y), ⟨hx, hy⟩, rfl⟩, front_join _ _⟩

/-- The factor 2/d in the mixed-volume comparison of §5.5. -/
theorem first_difference (hh : 0 < h) (X : Body (m + 2)) :
    ((m + 2 : ℕ) : ℝ) * (first (K₁ m h) X - first (K₀ m h) X) =
      2 * (mixedArea volume (mapBody (front m) X) (B₁ h) -
        mixedArea volume (mapBody (front m) X) (B₀ h)) := by
  obtain ⟨h₀, h₁, _⟩ := base_areas hh
  rw [K₀, K₁, mul_sub, first_prism (K₁_finite m h) (K₁_interior m h),
    first_prism (K₀_finite m h) (K₀_interior m h), h₀, h₁, unit_volume]
  ring

theorem first_at_test (hs : 0 < s) {P : Body (m + 2)} (ht : (gridFan (m + 2) hs).IsTest P) :
    first (K₁ m (slope s)) P = first (K₀ m (slope s)) P := by
  have he := first_difference (slope_pos hs) P
  rw [B₀, B₁, mixedArea_add_right, mixedArea_add_right, triangle_test hs ht, sub_self,
    mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

theorem first_at_L (m : ℕ) (hh : 0 < h) : first (K₁ m h) (L m h) = first (K₀ m h) (L m h) := by
  have he := first_difference hh (L m h)
  obtain ⟨_, h₀, h₁⟩ := mid_areas hh
  rw [L, front_prism, mixedArea_symm volume (mid h) (B₁ h),
    mixedArea_symm volume (mid h) (B₀ h), h₀, h₁, sub_self, mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

theorem first_at_K₀ (m : ℕ) (hh : 0 < h) :
    first (K₁ m h) (K₀ m h) - first (K₀ m h) (K₀ m h) = 4 * b h / ((m + 2 : ℕ) : ℝ) := by
  have he := first_difference hh (K₀ m h)
  obtain ⟨h₀, _, h₁⟩ := base_areas hh
  rw [K₀, front_prism, h₁, mixedArea_diagonal _ PlanarCorner.plane_finrank, h₀] at he
  rw [K₀, eq_div_iff (by positivity)]
  linarith

end Papers.HeineShephard.Comparison.Sharp

end
