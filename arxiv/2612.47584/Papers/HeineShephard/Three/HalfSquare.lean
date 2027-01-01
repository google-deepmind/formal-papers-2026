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

public import Papers.HeineShephard.PlanarRealization.StripRectangle
public import Papers.HeineShephard.Three.Sphere
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients

/-!
# The two quadratics in the introduction

Four copies of any body of area 1 / 2 give the first form. Setting the diagonal
to zero preserves the six mixed areas and the quadratic Lorentzian condition,
but then the Plücker relation forces a degenerate triangle.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Planar

open Matrix MeasureTheory
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm

/-- All sixteen entries of the mixed-area matrix for the half-square are 1 / 2. -/
def halfMatrix : Mat 4 := Matrix.of fun _ _ => 1 / 2

theorem half_square (K : PlanarBody) (hk : volume.real (K : Set Point) = 1 / 2) :
    mixedMatrix (fun _ => K : Tuple 4) = halfMatrix ∧
    ∀ x : Vec 4, quad (mixedMatrix (fun _ => K)) x = 1 / 2 * (∑ i, x i)^2 := by
  have hm : mixedMatrix (fun _ => K : Tuple 4) = halfMatrix := by
    ext i j
    rw [mixedMatrix_apply, mixedArea_diagonal volume (by simp [Point, Module.finrank_prod]), hk]
    rfl
  refine ⟨hm, fun x => ?_⟩
  rw [hm]
  simp only [quad, halfMatrix, of_apply, Fin.sum_univ_four]
  ring

/-- The diagonal alone distinguishes these two nonnegative Lorentzian forms
with identical mixed areas. -/
theorem heine_comparison :
    Nonnegative halfMatrix ∧ AtMostOnePositive halfMatrix ∧ IsMixedArea halfMatrix ∧
    (∀ i j, i ≠ j → halfMatrix i j = heineMatrix (1 / 2) i j) ∧
    Nonnegative (heineMatrix (1 / 2)) ∧ AtMostOnePositive (heineMatrix (1 / 2)) ∧
    ¬ IsMixedArea (heineMatrix (1 / 2)) := by
  have hs : halfMatrix.IsSymm := Matrix.IsSymm.ext fun _ _ => rfl
  have h : IsMixedArea halfMatrix := by
    let K := Probes.rectangle 1 (1 / 2)
    have hk : volume.real (K : Set Point) = 1 / 2 := by
      rw [← mixedArea_diagonal volume (by simp [Point, Module.finrank_prod])]
      have hm := (Probes.rectangle_widths (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).2.2
      change 2 * mixedArea volume K K = _ at hm
      linarith
    exact (isMixedArea_iff_matrix hs).mpr ⟨_, (half_square K hk).1⟩
  refine ⟨fun _ _ => by norm_num [halfMatrix], h.one_positive hs (by decide), h,
    fun i j hij => by simp [halfMatrix, heineMatrix, hij], heineMatrix_nonnegative (by norm_num),
    (indexOne_iff (heineMatrix_symm _)).mp ?_, heine_unrealizable⟩
  obtain ⟨f, hf⟩ := heine_index
  refine ⟨f, fun x hx => ?_⟩
  have h₁ := hf x hx
  rw [pairing_sum] at h₁ ⊢
  norm_num [heineMatrix, Fin.sum_univ_four] at h₁ ⊢
  linarith

theorem plucker_identity (a b c d : Point) :
    determinant a b * determinant c d + determinant a d * determinant b c =
      determinant a c * determinant b d := by
  unfold determinant
  ring

private theorem abs_triangle {x y z : ℝ} (h : x + z = y) :
    |x| = |y| + |z| ∨ |y| = |x| + |z| ∨ |z| = |x| + |y| := by
  simp only [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> first | left; linarith | right; left; linarith | right; right; linarith

open VolumePolynomials in
private theorem translated_bar (P : PlanarBody) (hz : volume.real (P : Set Point) = 0) :
    ∃ a v : Point, P = translateBody a (PlanarCorner.segmentBody v) := by
  obtain ⟨a, b, hab⟩ := segment_of_zero_area P hz
  have he (v : Point) : PlanarCorner.segmentBody v =
      translateBody ((-(1 / 2):ℝ) • v) (segmentBody 0 v) := by
    apply ConvexBody.ext
    change centeredSegment v = _
    rw [centeredSegment_eq_translate, translateBody, ConvexBody.coe_add, coe_pointBody,
      coe_segmentBody, segment_eq_image]
    simp only [smul_zero, zero_add]
    rfl
  refine ⟨a - ((-(1 / 2):ℝ) • (b - a)), b - a, ?_⟩
  rw [he, translateBody_translate, sub_add_cancel, translate_segmentBody, add_zero,
    add_sub_cancel]
  exact ConvexBody.ext hab

/-- In a hollow realization all four bodies are segments, possibly points.
The determinant identity then forces equality in a triangle inequality. -/
theorem Realized.hollow_triangle {B : Mat 4} (h : Realized B) (hz : ∀ i, B i i = 0) :
    TriangleEquality B := by
  obtain ⟨K, rfl⟩ := h
  have hae (i) : volume.real (K i : Set Point) = 0 := by
    rw [← mixedArea_diagonal volume (by simp [Point, Module.finrank_prod])]
    exact hz i
  choose a v hv using fun i => translated_bar _ (hae i)
  have he (i j) : 2 * mixedMatrix K i j = |determinant (v i) (v j)| := by
    rw [mixedMatrix_apply, hv i, hv j, mixedArea_translate, mixedArea_segments]
  have hp := abs_triangle (plucker_identity (v 0) (v 1) (v 2) (v 3))
  simp only [abs_mul, ← he] at hp
  unfold TriangleEquality X Y Z
  rcases hp with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

end Papers.HeineShephard.Planar

end
end
