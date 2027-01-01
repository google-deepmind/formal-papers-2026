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

public import Papers.HeineShephard.Forcing.Rectangles

/-!
# The convergent shear series for the cubic (6.5)

Centered segments differ by translations from the segments in the paper.
With this convention twice the body is *equal* to the vertical segment
plus its sheared image.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MixedVolume.IndexedSeries MixedVolume.SeriesSupport

/-- The extra segment in the projected plane. -/
def E : K2 := bar (0, 1)

/-- The j-th generating vector, with geometric weight already included. -/
def term (j : ℕ) : P2 := ((1 / 2 : ℝ) ^ (j + 1)) • ((j : ℝ), 1)

theorem term_summable : Summable fun j => ‖term j‖ := by
  have hn := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := (1 / 2 : ℝ)) (by norm_num)
  have hc := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hn.add hc)
  intro j
  simp only [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (1 / 2) ^ (j + 1)), Prod.norm_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    norm_one, pow_one]
  rw [pow_succ]
  rcases le_total (j : ℝ) 1 with h | h
  · rw [max_eq_right h]
    nlinarith [show 0 ≤ (j : ℝ) * (1 / 2 : ℝ) ^ j by positivity,
      show 0 ≤ (1 / 2 : ℝ) ^ j by positivity]
  rw [max_eq_left h]
  nlinarith [show 0 ≤ (j : ℝ) * (1 / 2 : ℝ) ^ j by positivity,
    show 0 ≤ (1 / 2 : ℝ) ^ j by positivity]

/-- The realising body Z, an infinite Minkowski sum. -/
def Z : K2 := segmentSeriesBody term term_summable

theorem term_zero : term 0 = (1 / 2 : ℝ) • ((0, 1) : P2) := by simp [term]

theorem term_succ (j : ℕ) : term (j + 1) = (1 / 2 : ℝ) • R (term j) := by
  ext <;> simp [term, pow_succ] <;> ring

theorem series_equation : Z + Z = E + shear Z := by
  apply MixedVolume.SeriesSupport.ext
  intro l
  have he : (∑' j, |l (term (j + 1))|) =
      1 / 2 * ∑' j, |(l.comp R) (term j)| := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [term_succ, map_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rfl
  rw [MixedVolume.SeriesSupport.support_add, MixedVolume.SeriesSupport.support_add,
    E, shear, support_map, support_bar, Z, support_series, support_series,
    (summable_abs_image l term term_summable).tsum_eq_zero_add, he, term_zero,
    map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

theorem vertical_height : ht E = 1 := by simp [E, ht, breadth_bar]

theorem series_height : ht Z = 1 := by
  have he := congrArg ht series_equation
  rw [ht_add, ht_add, vertical_height, shear, R, ht_tilt, abs_one, one_mul] at he
  linarith

theorem series_breadth (l : L2) : breadth Z l = ∑' j, |l (term j)| := by
  simp only [breadth, Z, support_series, show ∀ x : P2, (-l) x = -l x from fun _ => rfl, abs_neg]
  ring

theorem series_width : breadth Z xAxis = 1 ∧ breadth (shear Z) xAxis = 2 := by
  have h : breadth (shear Z) xAxis = breadth Z xAxis + ht Z := by
    rw [shear, breadth_map, ht, series_breadth, series_breadth, series_breadth,
      ← (summable_abs_image xAxis term term_summable).tsum_add
        (summable_abs_image yAxis term term_summable)]
    apply tsum_congr
    intro j
    simp only [ContinuousLinearMap.comp_apply, R_apply, xAxis_apply, yAxis_apply]
    have hp : 0 ≤ (term j).1 := by simp [term]
    have hq : 0 ≤ (term j).2 := by simp [term]
    rw [abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg (add_nonneg hp hq)]
  have he := congrArg (fun K => breadth K xAxis) series_equation
  simp only [breadth_add, E, breadth_bar, xAxis_apply, abs_zero] at he
  constructor <;> linarith [series_height]

theorem series_areas : area Z = 2 / 3 ∧ mixed Z = 5 / 6 := by
  have hA := congrArg area series_equation
  rw [area_plus, area_plus, polar_self, E, area_bar, bar_polar, detDir_vertical,
    series_width.2, shear, R, area_tilt, abs_one] at hA
  have hV := congrArg (polar Z) series_equation
  rw [polar_add_right, polar_add_right, polar_self, E, polar_bar, detDir_vertical,
    series_width.1, abs_one, polar_eq] at hV
  constructor <;> linarith

end Papers.HeineShephard.Arithmetic.Forcing
