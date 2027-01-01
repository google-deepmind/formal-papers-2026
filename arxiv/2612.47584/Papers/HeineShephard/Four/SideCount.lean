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

public import Papers.HeineShephard.Four.Contraction

/-!
# Deficit bounds in terms of actual edge counts

The diagonal terms of the squared profile give the estimate for L² on
page 18. Every polygon can be used in the middle slot of Lemma 4.2, so
the resulting lower bound on edge count holds for all three polygons.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

/-- The diagonal of the corner pairing contributes exactly the sum of
the products of the absolute coordinate lengths. -/
theorem sum_abs_products_le (hb : Represents B b) :
    ∑ j, |(b j).1 * (b j).2| ≤ 2 * deficit B := by
  rw [deficit_eq hb, cornerPairing]
  refine sum_le_sum fun j _ => ?_
  have hd (e : Plane) : |e.1 * e.2| = pairKernel e e := by
    by_cases hx : e.1 = 0
    · simp [hx, pairKernel_eq_min]
    by_cases hy : e.2 = 0
    · simp [hy, pairKernel_eq_min]
    rw [pairKernel_eq_min, ite_eq_left ⟨mul_self_pos.mpr hx, mul_self_pos.mpr hy⟩,
      abs_mul, mul_comm |e.2|, min_self]
  exact (hd _).trans_le (single_le_sum (f := fun k => pairKernel (b j) (b k))
    (fun _ _ => pairKernel_nonnegative _ _) (mem_univ j))

/-- The side-count estimate on page 18, retaining any zero or split edges. -/
theorem edgeMoment_sq_le (hb : Represents B b) :
    edgeMoment b ^ 2 ≤ 2 * Fintype.card κ * deficit B := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : κ => (1 : ℝ))
    (fun j => Real.sqrt |(b j).1 * (b j).2|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (abs_nonneg _)] at h
  refine h.trans ?_
  rw [mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_abs_products_le hb) (Nat.cast_nonneg _)

theorem cornerLoss_nonneg (ha : Represents A a) (hb : Represents B b) (hc : Represents C c) :
    0 ≤ cornerLoss A B C := (cornerPairing_nonnegative a _).trans_eq (cornerLoss_eq ha hb hc).symm

private theorem side_bound {D x y : ℝ} (hb : Represents B b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ D) (h : D ≤ 2 * Real.sqrt (x * y) *
      min (Real.sqrt (width B * height B)) (edgeMoment b)) :
    D ^ 2 ≤ 8 * Fintype.card κ * x * deficit B * y := by
  have hi := h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hs := pow_le_pow_left₀ hd hi 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hx hy)] at hs
  refine hs.trans ?_
  have hm := mul_le_mul_of_nonneg_left (edgeMoment_sq_le hb)
    (show 0 ≤ 2 ^ 2 * (x * y) by positivity)
  exact hm.trans_eq (by ring)

/-- Use the improved estimate on the polygon with the fewest sides. -/
theorem cornerLoss_sq_sides (ha : Represents A a) (hb : Represents B b) (hc : Represents C c) :
    cornerLoss A B C ^ 2 ≤
      8 * (min (Fintype.card ι) (min (Fintype.card κ) (Fintype.card μ)) : ℕ) *
        deficit A * deficit B * deficit C := by
  have hd := cornerLoss_nonneg ha hb hc
  have h₁ := side_bound ha (deficit_nonneg hb) (deficit_nonneg hc) hd
    (corner_contraction_left ha hb hc)
  have h₂ := side_bound hb (deficit_nonneg ha) (deficit_nonneg hc) hd
    (corner_contraction ha hb hc)
  have h₃ := side_bound hc (deficit_nonneg ha) (deficit_nonneg hb) hd
    (corner_contraction_right ha hb hc)
  rcases min_choice (Fintype.card ι) (min (Fintype.card κ) (Fintype.card μ)) with h | h
  · rw [h]
    exact h₁.trans_eq (by ring)
  rw [h]
  rcases min_choice (Fintype.card κ) (Fintype.card μ) with h | h
  · rw [h]
    exact h₂
  rw [h]
  exact h₃.trans_eq (by ring)

/-- Completing the square gives the explicit upper bound on the gain on
page 18. The two displayed equations are the normalized area and mixed
coefficient relations on page 17. -/
theorem side_count_gain (ha : Represents A a) (hb : Represents B b) (hc : Represents C c)
    {R u T : ℝ} (hR : 1 < R) (hd : cornerLoss A B C = (R + 1) * (1 - T))
    (hx : deficit A = R - u * T) :
    (u - R) * T ≤
      2 * (min (Fintype.card ι) (min (Fintype.card κ) (Fintype.card μ)) : ℕ) *
        deficit B * deficit C := by
  have hl := cornerLoss_nonneg ha hb hc
  rw [hd] at hl
  have ht := nonneg_of_mul_nonneg_right hl (by linarith : 0 < R + 1)
  have he : (u - R) * T ≤ cornerLoss A B C - deficit A := by linarith only [hx, hd, ht]
  refine he.trans (sub_le_iff_le_add.mpr ?_)
  let m := min (Fintype.card ι) (min (Fintype.card κ) (Fintype.card μ))
  have h := cornerLoss_sq_sides ha hb hc
  have hp := deficit_nonneg ha
  have hq := deficit_nonneg hb
  have hr := deficit_nonneg hc
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h, sq_nonneg (2 * (m : ℝ) * deficit B * deficit C - deficit A)]

/-- Exact scale estimate on p. 17. Here `v` is the second coefficient
parameter denoted by `b` in (4.1). -/
theorem normalization_loss (ha : Represents A a) (hb : Represents B b) (hc : Represents C c)
    {R u v T ε : ℝ} (hR : 1 < R) (hu : R ≤ u) (hv : 1 - ε ≤ v)
    (hT : 0 < T) (hε : 0 < ε) (hw : width B = 1) (hh : height B = 1)
    (hd : cornerLoss A B C = (R + 1) * (1 - T))
    (hx : deficit A = R - u * T) (hz : deficit C = 1 - v * T) :
    (R - 1) ^ 2 * (1 - T) ≤ 4 * R * ε := by
  have hl := cornerLoss_nonneg ha hb hc
  rw [hd] at hl
  have ht := nonneg_of_mul_nonneg_right hl (by linarith : 0 < R + 1)
  have hr := zero_lt_one.trans hR
  rcases ht.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    positivity
  have h₁ : deficit A ≤ R * (1 - T) := by
    linarith only [hx, mul_le_mul_of_nonneg_right hu hT.le]
  have h₂ : deficit C ≤ 1 - T + ε := by
    linarith only [hz, mul_le_mul_of_nonneg_right hv hT.le, mul_nonneg hε.le hp.le]
  have h₃ := mul_le_mul h₁ h₂ (deficit_nonneg hc) (mul_nonneg hr.le hp.le)
  have hi := (corner_contraction ha hb hc).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  rw [hw, hh, one_mul, Real.sqrt_one, mul_one, hd] at hi
  have hs := pow_le_pow_left₀ hl hi 2
  rw [mul_pow (2 : ℝ), Real.sq_sqrt (mul_nonneg (deficit_nonneg ha) (deficit_nonneg hc))] at hs
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hs, h₃]

/-- At the order of growth in (4.2), each polygon needs at least a
constant times log(1/ε) sides. The constant and the smallness threshold
depend only on the aspect ratio and the gain in the hypothesis. -/
theorem logarithmic_side_count (ha : Represents A a) (hb : Represents B b)
    (hc : Represents C c) {R u v T ε d : ℝ} (hR : 1 < R) (hu : R ≤ u) (hv : 1 - ε ≤ v)
    (hT : 0 < T) (hε : 0 < ε) (hw : width B = 1) (hh : height B = 1)
    (hd : cornerLoss A B C = (R + 1) * (1 - T))
    (hx : deficit A = R - u * T) (hy : deficit B = 1 - v * T) (hz : deficit C = 1 - v * T)
    (hsmall : (1 + 4 * R / (R - 1) ^ 2) * ε ≤ 1 / 2)
    (hgain : d * ε ^ 2 * Real.log (1 / ε) ≤ u - R) :
    d / (4 * (1 + 4 * R / (R - 1) ^ 2) ^ 2) * Real.log (1 / ε) ≤
      (min (Fintype.card ι) (min (Fintype.card κ) (Fintype.card μ)) : ℕ) := by
  let K := 1 + 4 * R / (R - 1) ^ 2
  let m := min (Fintype.card ι) (min (Fintype.card κ) (Fintype.card μ))
  have hr := zero_lt_one.trans hR
  have hk : 0 < K := by unfold K; positivity
  have hl := cornerLoss_nonneg ha hb hc
  rw [hd] at hl
  have ht := nonneg_of_mul_nonneg_right hl (by linarith : 0 < R + 1)
  have hs : 1 - T ≤ 4 * R / (R - 1) ^ 2 * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hR)), mul_comm]
    exact normalization_loss ha hb hc hR hu hv hT hε hw hh hd hx hz
  have hupp : 1 - T + ε ≤ K * ε := by unfold K; linarith only [hs]
  have h₀ : 1 / 2 ≤ T := by linarith only [hupp.trans hsmall, hε]
  have he : deficit B ≤ K * ε := by
    refine le_trans ?_ hupp
    linarith only [hy, mul_le_mul_of_nonneg_right hv hT.le, mul_nonneg hε.le ht]
  have he' : deficit C ≤ K * ε := by rwa [hz, ← hy]
  have hgain' := side_count_gain ha hb hc hR hd hx
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul he he' (deficit_nonneg hc) (mul_pos hk hε).le)
    (show 0 ≤ 2 * (m : ℝ) by positivity)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 4 * K ^ 2 by positivity)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hε)
  linarith only [hgain, hgain', hm, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu)]

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
