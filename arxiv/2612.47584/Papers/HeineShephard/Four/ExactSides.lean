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

public import Papers.HeineShephard.Four.SideDirections

/-!
# Exact side counts for the geometric construction

The horizontal increments form the decreasing geometric series in (4.7).
Their sum is smaller than the amplitude. Multiplying it by the vertical
sum bounds either component sum of the merged cut and gives a quantity
tending to zero with the prescribed loss. The distinct slopes and the four
remaining axial sides are counted as exposed directions.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Papers.HeineShephard.VolumePolynomials.SectionFour

open PlanarInteraction PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges
open Planar PolytopeGeometry OAI.Paper092

variable {m : ℝ}

/-- The product controlling the two merged component sums tends to zero
for both the single and double cuts. -/
theorem tendsto_component_product (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ =>
      let n := cutLength ε
      let a := Real.sqrt (amplitudeSq n ε m)
      (∑ i, |(progression n a i).1|) * (∑ i, |(progression n a i).2|)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => mul_nonneg (by positivity) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
    with ε hε hsmall
  have he : 0 < ε := hε
  obtain ⟨hn, hs, _⟩ := length_bounds he (le_of_lt hsmall)
  have ha := Real.sqrt_pos.mpr (amplitude_pos hn he hm)
  refine (component_product_lt ha (fits_of_amplitude hn hm he hs)).le.trans (Real.sqrt_le_sqrt ?_)
  have hn' : 2 ≤ (cutLength ε : ℝ) := by exact_mod_cast hn
  exact div_le_self he.le (by nlinarith : 1 ≤ 2 * m * cutLength ε)

private theorem dyadic_slope {p q : Plane} {i j : ℤ} {t : ℝ} (ht : 0 < t)
    (hp : p.2 / |p.1| = (2 : ℝ) ^ (i + i)) (hq : q.2 / |q.1| = (2 : ℝ) ^ (j + j))
    (h : p = t • q) : i = j := by
  rw [h, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos ht,
    mul_div_mul_left _ _ ht.ne', hq] at hp
  have he := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hp
  omega

private theorem ratio_eq (k : ℤ) {w : ℝ} (hw : 0 < w) :
    w * 2 ^ k / |w * 2 ^ (-k)| = (2 : ℝ) ^ (k + k) := by
  rw [abs_of_pos (by positivity), mul_div_mul_left _ _ hw.ne', zpow_neg,
    div_inv_eq_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem progression_directions {n : ℕ} {a : ℝ} (ha : 0 < a) (i j : Fin n)
    (t : ℝ) (ht : 0 < t) (h : progression n a i = t • progression n a j) : i = j := by
  have h' := dyadic_slope (p := progression n a i) (q := progression n a j) ht
    (ratio_eq (i.val + 1) ha) (ratio_eq (j.val + 1) ha) h
  omega

private theorem merged_directions {n : ℕ} {c : ℝ} (hc : 0 < c) (i j : Offsets n)
    (t : ℝ) (ht : 0 < t) (h : merged n c i = t • merged n c j) : i = j := by
  have hp (l : Offsets n) :
      (merged n c l).2 / |(merged n c l).1| = (2 : ℝ) ^ (offset l + offset l) := by
    simp only [merged, abs_neg]
    exact ratio_eq _ (mul_pos hc (weight_pos l))
  have he := dyadic_slope ht (hp i) (hp j) h
  rcases i with i | i <;> rcases j with j | j <;> simp only [offset, Sum.elim_inl,
    Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at * <;> omega

/-- Exact side counts for the realizing polygons of (4.7). A bound by k
orientations is possible exactly when k reaches the stated threshold. -/
theorem geometric_side_count {R ε : ℝ} (hR : 1 < R) (he : 0 < ε) (hs : ε ≤ 1 / 16) :
    let n := cutLength ε
    let q := amplitudeSq n ε 1
    ∃ (A B : ConvexBody Plane) (r : ℝ), 0 < r ∧
      Realizes (fun i => r • cubicTuple A B B i) (cutFamily n R q 1) ∧
      IsFiniteHull (A : Set Plane) ∧ IsFiniteHull (B : Set Plane) ∧
      (∀ k, HasCommonDirections (fun _ : Fin 1 => fromPlane A) k ↔ 2 * n + 3 ≤ k) ∧
      (∀ k, HasCommonDirections (fun _ : Fin 1 => fromPlane B) k ↔ n + 4 ≤ k) := by
  intro n q
  let a := Real.sqrt q
  let c := cutScale R q
  obtain ⟨hn, hsmall, _⟩ := length_bounds he hs
  have hq : 0 < q := amplitude_pos hn he le_rfl
  have ha : 0 < a := Real.sqrt_pos.mpr hq
  have heq : a ^ 2 = q := Real.sq_sqrt hq.le
  have hc : 0 < c := (by positivity : 0 < q / 2).trans_le (scale_bounds hR hq).1
  have hc' : c ≤ a ^ 2 := heq.symm ▸ (scale_bounds hR hq).2
  have hfit : 2 * a * 2 ^ n ≤ 1 := fits_of_amplitude hn le_rfl he hsmall
  have ht := (cut_estimates hn hR le_rfl (by norm_num) he (by linarith) hsmall).1
  obtain ⟨A, B, hA, hB, hd⟩ := one_cut hR ha hc hc' hfit
  obtain ⟨r, hr, hreal⟩ := hd.dilation hR heq ht
  refine ⟨A, B, r, hr, hreal, hA.polygon.1, hB.polygon.1, ?_, ?_⟩
  · have hp : 0 < volume.real (A : Set Plane) := by
      have hh := hd.areaA
      rw [deficit, hd.widthA, hd.heightA] at hh
      have hl := optimal_loss hR q 1 n
      unfold firstLoss at hl
      change 0 < retained n R q 1 at ht
      unfold c at hh
      linarith [mul_pos (zero_lt_one.trans hR) ht]
    have hcard : Fintype.card (Offsets n) + 4 = 2 * n + 3 := by
      rw [card_offsets (by unfold n; omega)]
      unfold n
      omega
    obtain ⟨hx, hy⟩ := merged_component_bound ha hc hc' n
    have hu := (component_product_lt ha hfit).trans_le (amplitude_le_one ha hfit)
    intro k
    rw [← hcard]
    refine hA.side_count hp (hd.widthA.symm ▸ hx.trans_lt hu)
      (hd.heightA.symm ▸ hy.trans_lt (hu.trans hR)) ?_ (merged_directions hc)
    intro i
    have := weight_pos i
    simp only [merged, neg_ne_zero]
    constructor <;> positivity
  · have hp : 0 < volume.real (B : Set Plane) := by
      have hh := hd.areaB
      rw [deficit, hd.widthB, hd.heightB, heq] at hh
      have hl : squareLoss n q 1 ≤ ε := squareLoss_bound hn le_rfl he
      unfold squareLoss at hl
      linarith
    obtain ⟨hx, hy⟩ := progression_strict ha hfit
    intro k
    rw [← Fintype.card_fin n]
    refine hB.side_count hp (hd.widthB.symm ▸ hx.trans_le (amplitude_le_one ha hfit))
      (hd.heightB.symm ▸ hy) ?_ (progression_directions ha)
    intro i
    simp only [progression]
    constructor <;> positivity

end Papers.HeineShephard.VolumePolynomials.SectionFour

end

end
