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

public import Papers.HeineShephard.Three.Window

/-!
# Axis intercepts of the three shadows

Points lying over a vertex of one projected hull can contribute to
another projection. These bounds ensure that every such extra point
is already in the desired planar hull.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

/-- Four points at distance r along the two coordinate axes. -/
def intercepts (r : ℝ) : Set Point := {(r, 0), (-r, 0), (0, r), (0, -r)}

variable {S : Set Point} {r p t : ℝ}

private theorem origin (h : Convex ℝ S) (hs : intercepts r ⊆ S) : (0 : Point) ∈ S := by
  simp only [intercepts, insert_subset_iff, singleton_subset_iff] at hs
  have H := h hs.1 hs.2.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  convert H using 1
  ext <;> simp

private theorem shrink (h : Convex ℝ S) (hs : intercepts r ⊆ S)
    (hp : 0 ≤ p) (hr : p ≤ r) : intercepts p ⊆ S := by
  rcases hr.eq_or_lt with rfl | hr
  · exact hs
  have hr' := hp.trans_lt hr
  have H := fun {z : Point} (hz : z ∈ S) =>
    h.smul_mem_of_zero_mem (origin h hs) hz
      (show p / r ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hp hr'.le, (div_le_one hr').2 hr.le⟩)
  simp only [intercepts, insert_subset_iff, singleton_subset_iff] at hs ⊢
  simpa only [Prod.smul_mk, smul_eq_mul, mul_neg, mul_zero, div_mul_cancel₀ _ hr'.ne'] using
    And.intro (H hs.1) (And.intro (H hs.2.1) (And.intro (H hs.2.2.1) (H hs.2.2.2)))

theorem in_window (t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    intercepts p ⊆ convexHull ℝ (window t) := by
  have H := convex_convexHull ℝ (window t)
  apply shrink H _ hp hp'
  have hs : window t ⊆ convexHull ℝ (window t) := subset_convexHull _ _
  simp only [window, insert_subset_iff, singleton_subset_iff] at hs
  simp only [intercepts, insert_subset_iff, singleton_subset_iff]
  obtain ⟨a, b, c, d, e, f, g, i⟩ := hs
  have avg {x y z : Point} (hx : x ∈ convexHull ℝ (window t))
      (hy : y ∈ convexHull ℝ (window t))
      (he : z = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) : z ∈ convexHull ℝ (window t) :=
    he.symm ▸ H hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  refine ⟨avg a b ?_, avg c d ?_, avg e g ?_, avg f i ?_⟩
  all_goals
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

theorem in_rectangle (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1 - p) :
    intercepts t ⊆ convexHull ℝ (tiltedRectangle p) := by
  have H := convex_convexHull ℝ (tiltedRectangle p)
  apply shrink H _ ht ht'
  have hs : tiltedRectangle p ⊆ convexHull ℝ (tiltedRectangle p) := subset_convexHull _ _
  simp only [tiltedRectangle, insert_subset_iff, singleton_subset_iff] at hs
  simp only [intercepts, insert_subset_iff, singleton_subset_iff]
  obtain ⟨a, b, c, d⟩ := hs
  have comb {x y z : Point} (hx : x ∈ convexHull ℝ (tiltedRectangle p))
      (hy : y ∈ convexHull ℝ (tiltedRectangle p))
      (he : z = (1 / (1 + p)) • x + (p / (1 + p)) • y) :
      z ∈ convexHull ℝ (tiltedRectangle p) :=
    he.symm ▸ convex_iff_div.1 H hx hy zero_le_one hp (by positivity)
  refine ⟨comb a d ?_, comb b c ?_, comb c b ?_, comb d a ?_⟩
  all_goals
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

theorem in_diamond {x y : ℝ} (h : |x| + |y| ≤ 1) :
    (x, y) ∈ convexHull ℝ (intercepts 1) := by
  have H := convex_convexHull ℝ (intercepts 1)
  have hs : intercepts 1 ⊆ convexHull ℝ (intercepts 1) := subset_convexHull _ _
  have hx : ∃ v ∈ convexHull ℝ (intercepts 1), |x| • v = (x, 0) := by
    rcases le_total 0 x with hx | hx
    · exact ⟨(1, 0), hs (by simp [intercepts]), by simp [abs_of_nonneg hx]⟩
    · exact ⟨(-1, 0), hs (by simp [intercepts]), by simp [abs_of_nonpos hx]⟩
  have hy : ∃ v ∈ convexHull ℝ (intercepts 1), |y| • v = (0, y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨(0, 1), hs (by simp [intercepts]), by simp [abs_of_nonneg hy]⟩
    · exact ⟨(0, -1), hs (by simp [intercepts]), by simp [abs_of_nonpos hy]⟩
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  obtain ⟨z, hz, eq⟩ := H.exists_mem_add_smul_eq ha hb (abs_nonneg x) (abs_nonneg y)
  have hz' := H.smul_mem_of_zero_mem (origin H hs) hz ⟨add_nonneg (abs_nonneg x) (abs_nonneg y), h⟩
  simpa [eq, ea, eb] using hz'

end Papers.HeineShephard.Planar.Coordinate

end
