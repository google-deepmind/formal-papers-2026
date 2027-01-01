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

public import Papers.HeineShephard.Three.ProjectionModel

/-!
# Realizing six positive projection areas

Order the square roots of the three opposite products as Y ≤ Z ≤ X.
The normalized model has areas 2X/Z, 2Y/Z and 2 in opposite pairs.
The largest-side inequality is exactly the constraint p ≤ t.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

variable {a b c d e f : ℝ}

private theorem normalized {X Y Z : ℝ} (hy : 0 < Y) (hyz : Y ≤ Z)
    (hzx : Z ≤ X) (hx : X ≤ Y + Z) :
    Feasible (2 * X / Z) (2 * Y / Z) 2 2 (2 * Y / Z) (2 * X / Z) := by
  have hz := hy.trans_le hyz
  let t := Real.sqrt (2 - X / Z)
  let p := Real.sqrt (1 - Y / Z)
  have h₁ : 0 ≤ 1 - Y / Z := sub_nonneg.mpr ((div_le_one hz).mpr hyz)
  have h₂ : 1 - Y / Z ≤ 2 - X / Z := by
    have := div_le_div_of_nonneg_right hx hz.le
    rw [add_div, div_self hz.ne'] at this
    linarith
  have h₃ : 2 - X / Z ≤ 1 := by linarith [(one_le_div hz).mpr hzx]
  have hpt : p ≤ t := Real.sqrt_le_sqrt h₂
  have ht : t ≤ 1 := (Real.sqrt_le_one).mpr h₃
  have h := model_areas (Real.sqrt_nonneg _) hpt ht
  have hx' : 4 - 2 * t ^ 2 = 2 * X / Z := by
    rw [show t ^ 2 = 2 - X / Z from Real.sq_sqrt (h₁.trans h₂)]
    ring
  have hy' : 2 * (1 - p ^ 2) = 2 * Y / Z := by
    rw [show p ^ 2 = 1 - Y / Z from Real.sq_sqrt h₁]
    ring
  rwa [hx', hy'] at h

private theorem ratio {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y / (2 * Real.sqrt (x * y) / z) ^ 2 = z ^ 2 / 2 ^ 2 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hx hy).le, div_div_eq_mul_div]
  field_simp

private theorem ordered (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hyz : Real.sqrt (b * e) ≤ Real.sqrt (c * d))
    (hzx : Real.sqrt (c * d) ≤ Real.sqrt (a * f))
    (hx : Real.sqrt (a * f) ≤ Real.sqrt (b * e) + Real.sqrt (c * d)) :
    Feasible a b c d e f := by
  have h := normalized (by positivity) hyz hzx hx
  apply rescale h (by positivity) (by positivity) (by positivity) ha hb hc hd
  · rw [ratio ha hf, ratio hb he]
  · rw [ratio ha hf, Real.sq_sqrt (mul_pos hc hd).le]

private theorem last_two (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hyz : Real.sqrt (b * e) ≤ Real.sqrt (c * d))
    (hx : Real.sqrt (a * f) ≤ Real.sqrt (b * e) + Real.sqrt (c * d))
    (hz : Real.sqrt (c * d) ≤ Real.sqrt (a * f) + Real.sqrt (b * e)) :
    Feasible a b c d e f := by
  rcases le_total (Real.sqrt (c * d)) (Real.sqrt (a * f)) with h | h
  · exact ordered ha hb hc hd he hf hyz h hx
  rcases le_total (Real.sqrt (a * f)) (Real.sqrt (b * e)) with h' | h'
  · exact swapYZ (swapXY (ordered hc ha hb he hf hd h' hyz hz))
  · exact swapXY (swapYZ (swapXY (ordered hc hb ha hf he hd h' h (by rwa [add_comm]))))

theorem positive_case (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : RootTriangle a b c d e f) : Feasible a b c d e f := by
  rcases le_total (Real.sqrt (b * e)) (Real.sqrt (c * d)) with h' | h'
  · exact last_two ha hb hc hd he hf h' h.1 h.2.2
  · exact swapYZ (last_two ha hc hb he hd hf h' (h.1.trans_eq (add_comm _ _)) h.2.1)

end Papers.HeineShephard.Planar.Coordinate

end
