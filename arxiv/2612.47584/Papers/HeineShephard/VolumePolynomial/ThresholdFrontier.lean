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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.ThresholdScalar
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence

namespace Papers.HeineShephard

@[expose] public section GeometricThreshold

/-! # The geometric estimates for the logarithmic gap

The upper estimate allows the averaged body in the higher-dimensional lift:
its area may exceed `2*s*T`. The lower estimate constructs actual planar
bodies and the exact attaining optimizer. All mixed areas and mixed volumes
are the coefficient functionals of their actual Lebesgue volume polynomials.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

theorem IsInteraction.area_ge_inputs {B C Q : ConvexBody Plane}
    (hQ : IsInteraction B C Q)
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real
      (Q : Set Plane) := by
  obtain ⟨R, hR, hRa⟩ := exists_interaction_area_ge_max B C hBw hBh hCw hCh
  rwa [interaction_area_unique hR hQ] at hRa

theorem geometric_slice_lower_bound {A Q : ConvexBody Plane} {s T z : ℝ}
    (hs : 0 < s) (hT : 0 < T)
    (hAw : width A = 1) (hAh : height A = s)
    (hAa : 2 * s * T ≤ volume.real (A : Set Plane))
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hz : 2 * T * z = 2 * mixedArea volume A Q) :
    T ≤ 1 / 2 ∧
      sliceLowerBound s (1 / 2 - T) (1 / 2 - volume.real (Q : Set Plane)) ≤ z := by
  have hAupper := area_le_width_mul_height A
  rw [hAw, hAh, one_mul] at hAupper
  have hThalf : T ≤ 1 / 2 := by nlinarith
  have hQupper := area_le_width_mul_height Q
  rw [hQw, hQh, one_mul] at hQupper
  have hcorner := mixedArea_corner_inequality A Q
  rw [hAw, hAh, hQw, hQh, one_mul, mul_one] at hcorner
  simp only [one_mul] at hcorner
  have hproduct : (s - volume.real (A : Set Plane)) * (1 - volume.real (Q : Set Plane)) ≤
      (s - 2 * s * T) * (1 - volume.real (Q : Set Plane)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hroot := Real.sqrt_le_sqrt hproduct
  have hsqrt : Real.sqrt (4 * s * (1 / 2 - T) *
      (1 + 2 * (1 / 2 - volume.real (Q : Set Plane)))) =
      2 * Real.sqrt ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) := by
    rw [show 4 * s * (1 / 2 - T) * (1 + 2 * (1 / 2 - volume.real (Q : Set Plane))) =
      4 * ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hThalf, ?_⟩
  unfold sliceLowerBound
  rw [hsqrt]
  apply (div_le_iff₀ (show 0 < 1 - 2 * (1 / 2 - T) by linarith)).mpr
  nlinarith

theorem deficit_log_square_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hδs : δ ≤ s) (hsExp : s ≤ Real.exp (-1)) :
    δ ^ 2 * Real.log (1 / δ) ≤ 2 * s ^ 2 * Real.log (1 / s) := by
  have hlogS : 1 ≤ Real.log (1 / s) := by
    have h := Real.log_le_log hs hsExp
    rw [Real.log_exp, Real.log_div one_ne_zero hs.ne', Real.log_one] at *
    linarith
  have hsplit : Real.log (1 / δ) = Real.log (1 / s) + Real.log (s / δ) := by
    rw [Real.log_div one_ne_zero hδ.ne', Real.log_div one_ne_zero hs.ne',
      Real.log_div hs.ne' hδ.ne', Real.log_one]
    ring
  have hratio : Real.log (s / δ) ≤ s / δ :=
    (Real.log_le_sub_one_of_pos (div_pos hs hδ)).trans (by linarith)
  have hratioMul := mul_le_mul_of_nonneg_left hratio (sq_nonneg δ)
  have hcancel : δ ^ 2 * (s / δ) = s * δ := by field_simp [hδ.ne']
  rw [hcancel] at hratioMul
  have hsquare : δ ^ 2 ≤ s ^ 2 := by nlinarith
  have hfirst := mul_le_mul_of_nonneg_right hsquare (by linarith : 0 ≤ Real.log (1 / s))
  have hsecond : s * δ ≤ s ^ 2 * Real.log (1 / s) := by
    have hds := mul_le_mul_of_nonneg_left hδs hs.le
    have hlog := mul_le_mul_of_nonneg_left hlogS (sq_nonneg s)
    nlinarith
  rw [hsplit, mul_add]
  linarith

/-- The universal upper gap, in the form that also applies to the lifted model.
No equality assumption is imposed on the area of the averaged first body. -/
theorem geometric_threshold_upper {A B C Q : ConvexBody Plane} {s T z : ℝ}
    (hs : 0 < s) (hsmall : s < min (1 / 128) (Real.exp (-1))) (hT : 0 < T)
    (hAw : width A = 1) (hAh : height A = s)
    (hAa : 2 * s * T ≤ volume.real (A : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1)
    (hBa : volume.real (B : Set Plane) = T) (hCa : volume.real (C : Set Plane) = T)
    (hQ : IsInteraction B C Q) (hz : 2 * T * z = 2 * mixedArea volume A Q) :
    comparisonRoot s - z ≤ 34816 * s ^ 3 * Real.log (1 / s) := by
  have hs128 : s < 1 / 128 := hsmall.trans_le (min_le_left _ _)
  have hsExp : s ≤ Real.exp (-1) := (hsmall.trans_le (min_le_right _ _)).le
  have hlog : 0 ≤ Real.log (1 / s) := by
    apply Real.log_nonneg
    apply (one_le_div hs).mpr
    linarith
  by_cases hzr : comparisonRoot s ≤ z
  · have hnonneg : 0 ≤ 34816 * s ^ 3 * Real.log (1 / s) := by positivity
    linarith
  have hzlt : z < comparisonRoot s := lt_of_not_ge hzr
  obtain ⟨hThalf, hf⟩ := geometric_slice_lower_bound hs hT hAw hAh hAa hQ.1 hQ.2.1 hz
  let δ : ℝ := 1 / 2 - T
  let η : ℝ := 1 / 2 - volume.real (Q : Set Plane)
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδhalf : δ < 1 / 2 := by dsimp [δ]; linarith
  have hηδ : η ≤ δ := by
    have h := hQ.area_ge_inputs hBw hBh hCw hCh
    rw [hBa, hCa, max_self] at h
    dsimp [η, δ]
    linarith
  have himprove : sliceLowerBound s δ η < comparisonRoot s := hf.trans_lt hzlt
  obtain ⟨hδpos, hηpos, _, hδbound⟩ := improving_deficit_localization hs
    (by linarith) hδ hδhalf hηδ himprove
  have hδsmall : 2 * δ < min (1 / 64) (Real.exp (-1)) := by
    apply lt_min
    · linarith
    · have hsexp := hsmall.trans_le (min_le_right _ _)
      linarith
  have henergy : η ≤ 4352 * δ ^ 2 * Real.log (1 / δ) := by
    have h := interaction_area_lower_bound hBw hBh hCw hCh hQ hδpos hδsmall
      (show volume.real (B : Set Plane) = 1 / 2 - δ by rw [hBa]; dsimp [δ]; ring)
      (show volume.real (C : Set Plane) = 1 / 2 - δ by rw [hCa]; dsimp [δ]; ring)
    exact h
  have hlogCompare := deficit_log_square_le hδpos hs (by linarith) hsExp
  have hηbound : η ≤ 8704 * s ^ 2 * Real.log (1 / s) := by nlinarith
  have hscalar := improvement_le_four_mul hs (by linarith) hδ hδhalf hηδ himprove
  have hmult := mul_le_mul_of_nonneg_left hηbound (show 0 ≤ 4 * s by positivity)
  nlinarith

theorem reference_optimizer_fits {s η : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hη : 0 ≤ η) :
    Real.sqrt ((s - 2 * s * (1 / 2 - comparisonDeficit s)) /
      (1 - (1 / 2 - η))) ≤ min 1 s := by
  have hr := comparisonRoot_ge_one hs.le
  have hrpos := comparisonRoot_pos hs.le
  have hden : 0 < 1 - (1 / 2 - η) := by linarith
  have hratio : (s - 2 * s * (1 / 2 - comparisonDeficit s)) /
      (1 - (1 / 2 - η)) = s ^ 2 / (comparisonRoot s ^ 2 * (1 + 2 * η)) := by
    dsimp [comparisonDeficit]
    rw [show 1 - (1 / 2 - η) = (1 + 2 * η) / 2 by ring]
    have hp : 1 + 2 * η ≠ 0 := ne_of_gt (by linarith)
    field_simp [hrpos.ne', hp]; ring
  have hden' : 0 < comparisonRoot s ^ 2 * (1 + 2 * η) := by positivity
  have hden1 : 1 ≤ comparisonRoot s ^ 2 * (1 + 2 * η) := by
    have hr2 : 1 ≤ comparisonRoot s ^ 2 := by nlinarith
    have hp := mul_le_mul hr2 (show 1 ≤ 1 + 2 * η by linarith) (by norm_num) (by positivity)
    simpa only [one_mul] using hp
  have hsq : s ^ 2 / (comparisonRoot s ^ 2 * (1 + 2 * η)) ≤ s ^ 2 := by
    apply (div_le_iff₀ hden').mpr
    have h := mul_le_mul_of_nonneg_left hden1 (sq_nonneg s)
    simpa only [mul_one] using h
  rw [hratio]
  have hroot : Real.sqrt (s ^ 2 / (comparisonRoot s ^ 2 * (1 + 2 * η))) ≤ s :=
    (Real.sqrt_le_left hs.le).mpr hsq
  exact le_min (hroot.trans hs1) hroot

/-- Normalized lower witness for the logarithmic gap. The coefficient
normalization follows separately from the cubic slice or its lifted converse. -/
theorem geometric_threshold_lower_polygons {s : ℝ} (hs : 0 < s) (hsSmall : s ≤ 1 / 2) :
    ∃ A B C : ConvexBody Plane, ∃ T z : ℝ, 0 < T ∧
      width A = 1 ∧ height A = s ∧ volume.real (A : Set Plane) = 2 * s * T ∧
      width B = 1 ∧ height B = 1 ∧ width C = 1 ∧ height C = 1 ∧
      volume.real (B : Set Plane) = T ∧ volume.real (C : Set Plane) = T ∧
      6 * triple A B C = 2 * T * z ∧
      (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - z ∧
      PolytopeGeometry.IsFiniteHull (A : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (B : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (C : Set Plane) := by
  let δ := comparisonDeficit s
  have hδpos : 0 < δ := comparisonDeficit_pos hs
  have hδupper : δ ≤ s / 4 := comparisonDeficit_le_quarter hs.le
  have hδlower : s / 16 ≤ δ := comparisonDeficit_ge_sixteenth hs.le (by linarith)
  obtain ⟨B, Q, hBpoly, hQpoly, hBw, hBh, hBa, hQ, hQa, hgap⟩ :=
    logarithmic_lower_polygon_interaction_witness
    hδpos (by linarith)
  let T := 1 / 2 - δ
  let η := 1 / 2 - volume.real (Q : Set Plane)
  have hT : 0 < T := by dsimp [T]; linarith
  have hηδ : η ≤ δ := by dsimp [η]; linarith
  have hlogδ : 0 < Real.log (1 / δ) := by
    apply Real.log_pos
    apply (one_lt_div hδpos).mpr
    linarith
  have hηpos : 0 < η := by
    have hterm : 0 < (3 / 50 : ℝ) * δ ^ 2 * Real.log (1 / δ) := by positivity
    exact hterm.trans_le hgap
  have hq1 : volume.real (Q : Set Plane) < 1 := by dsimp [η] at hηpos; linarith
  have hfit := reference_optimizer_fits hs (by linarith : s ≤ 1) hηpos.le
  obtain ⟨A, hAw, hAh, hAa, hAQ, hApoly⟩ := optimizer_attains_finiteHull Q hQpoly hQ.1 hQ.2.1 hq1
    (show 2 * s * T ≤ s by dsimp [T]; nlinarith)
    (by simpa only [T, δ, η, sub_sub_cancel] using hfit)
  let z := sliceLowerBound s δ η
  have hsqrt : Real.sqrt (4 * s * δ * (1 + 2 * η)) =
      2 * Real.sqrt ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) := by
    rw [show 4 * s * δ * (1 + 2 * η) =
      4 * ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) by dsimp [η, T]; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz : 6 * triple A B B = 2 * T * z := by
    rw [hQ.2.2 A, hAQ]
    dsimp only [z, sliceLowerBound]
    rw [hsqrt, show 1 - 2 * δ = 2 * T by dsimp [T]; ring]
    field_simp [hT.ne']
  have himprove := (reference_improvement_bounds hs.le hsSmall hηpos.le
    (show η ≤ 1 by linarith)).1
  change s * η / 4 ≤ comparisonRoot s - z at himprove
  have hlog : Real.log (1 / s) ≤ Real.log (1 / δ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδpos (by linarith))
  have hlogs : 0 ≤ Real.log (1 / s) := Real.log_nonneg ((one_le_div hs).mpr (by linarith))
  have hsq : s ^ 2 / 256 ≤ δ ^ 2 := by nlinarith
  have hprod := mul_le_mul hsq hlog hlogs (sq_nonneg δ)
  change (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ η at hgap
  have hηlower : (3 / 12800) * s ^ 2 * Real.log (1 / s) ≤ η := by nlinarith
  have hscale := mul_le_mul_of_nonneg_left hηlower (show 0 ≤ s / 4 by positivity)
  refine ⟨A, B, B, T, z, hT, hAw, hAh, hAa, hBw, hBh, hBw, hBh, hBa, hBa, hz,
    ?_, hApoly, hBpoly, hBpoly⟩
  nlinarith

theorem geometric_threshold_lower {s : ℝ} (hs : 0 < s) (hsSmall : s ≤ 1 / 2) :
    ∃ A B C : ConvexBody Plane, ∃ T z : ℝ, 0 < T ∧
      width A = 1 ∧ height A = s ∧ volume.real (A : Set Plane) = 2 * s * T ∧
      width B = 1 ∧ height B = 1 ∧ width C = 1 ∧ height C = 1 ∧
      volume.real (B : Set Plane) = T ∧ volume.real (C : Set Plane) = T ∧
      6 * triple A B C = 2 * T * z ∧
      (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - z := by
  obtain ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh,
    hBa, hCa, hz, hgap, _, _, _⟩ := geometric_threshold_lower_polygons hs hsSmall
  exact ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh, hBa, hCa, hz, hgap⟩

end VolumePolynomials.PlanarInteraction

end
end GeometricThreshold

@[expose] public section BivariateCoordinates

/-! # Faithful conversion between two polynomial representations -/

open Polynomial
open scoped Polynomial.Bivariate

namespace VolumePolynomials

/-- Coordinate zero becomes the outer variable; coordinate one the inner variable. -/
noncomputable def twoVariableEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] ℝ[X][Y] :=
  (Polynomial.Bivariate.equivMvPolynomial ℝ).symm.trans Polynomial.Bivariate.swap

theorem twoVariableEquiv_eval (p : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (twoVariableEquiv p).evalEval y s = MvPolynomial.eval ![s, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [twoVariableEquiv, Polynomial.Bivariate.swap_C_C]
  | add p q hp hq =>
      simpa only [map_add, evalEval_add, MvPolynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
      rw [map_mul, evalEval_mul, MvPolynomial.eval_mul, hp]
      congr 1
      fin_cases i <;>
        simp [twoVariableEquiv,
          Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y,
          evalEval_C]

/-- Swapping the two variables preserves their actual scalar evaluations. -/
theorem bivariate_eval_swap (p : ℝ[X][Y]) (s y : ℝ) :
    (Polynomial.Bivariate.swap p).evalEval s y = p.evalEval y s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, evalEval_add, hp, hq]
  | monomial n a =>
      rw [Polynomial.Bivariate.swap_monomial, evalEval_mul, evalEval_map_C,
        evalEval_C]
      simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C, eval_X]

/-- Substituting a polynomial into the outer variable commutes with scalar evaluation. -/
theorem bivariate_eval_polynomial (p : ℝ[X][Y]) (q : ℝ[X]) (y : ℝ) :
    (p.eval q).eval y = p.evalEval y (q.eval y) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [eval_add, evalEval_add, hp, hr]
  | monomial n a => simp only [eval_monomial, eval_mul, eval_pow, evalEval, eval_C]

end VolumePolynomials

end BivariateCoordinates

@[expose] public section LogObstruction

/-!
# The analytic obstruction behind the logarithmic boundary gap

This file proves the nonalgebraicity mechanism for a boundary gap
with a logarithmic correction. The results are about
ordinary real polynomials and their actual evaluations. No assertion about
mixed volumes or semialgebraic sets is assumed in their definitions.
-/

open Filter Polynomial Asymptotics
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

/-- The elementary two-sided logarithmic estimates imply the two asymptotic
properties needed below. The upper constant need not be optimal. -/
theorem growth_of_two_sided_log_bounds {g : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hbound : ∀ᶠ x in atTop, c * Real.log x ≤ g x ∧ g x ≤ C * Real.log x) :
    Tendsto g atTop atTop ∧ g =O[atTop] Real.log := by
  constructor
  · exact tendsto_atTop_mono' atTop (hbound.mono fun _ h => h.1)
      (Tendsto.const_mul_atTop hc Real.tendsto_log_atTop)
  · apply IsBigO.of_bound C
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hxone
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hxone
    have hg : 0 ≤ g x := (mul_nonneg hc.le hlog).trans hx.1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg, abs_of_nonneg hlog] using hx.2

/-- Every polynomial of a logarithmically bounded function is negligible
compared with the independent variable. -/
theorem polynomial_comp_logBound_div_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) (p : ℝ[X]) :
    Tendsto (fun x => p.eval (g x) / x) atTop (𝓝 0) := by
  have hp : p.eval =O[atTop] fun y => y ^ p.natDegree := by
    simpa using p.isBigO_atTop_of_degree_le (X ^ p.natDegree)
      (by simp)
  have hpow : (fun x => g x ^ p.natDegree) =O[atTop]
      fun x => Real.log x ^ p.natDegree := hlog.pow _
  exact (((hp.comp_tendsto hg).trans hpow).trans_isLittleO
    Real.isLittleO_pow_log_id_atTop).tendsto_div_nhds_zero

/-- Allowing polynomial dependence on `1 / x` preserves the preceding bound. -/
theorem bivariate_comp_logBound_div_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) (p : ℝ[X][Y]) :
    Tendsto (fun x => p.evalEval (g x) x⁻¹ / x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [evalEval_add, add_div, zero_add] using hp.add hq
  | monomial n a =>
      have h := (polynomial_comp_logBound_div_tendsto_zero hg hlog a).mul
        (tendsto_inv_atTop_zero.pow n)
      simpa only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C,
        zero_mul, mul_div_right_comm] using h

/-- A nonzero polynomial evaluated along a function tending to infinity cannot
tend to zero. This also covers constant nonzero polynomials. -/
theorem polynomial_comp_not_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    {p : ℝ[X]} (hp : p ≠ 0) :
    ¬ Tendsto (fun x => p.eval (g x)) atTop (𝓝 0) := by
  intro h
  by_cases hn : p.natDegree = 0
  · have hpc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hval : p.coeff 0 = 0 := by
      rw [hpc] at h
      simpa only [eval_C, tendsto_const_nhds_iff] using h
    exact hp (by rw [hpc, hval, C_0])
  · have habs : Tendsto (fun x => |p.eval (g x)|) atTop atTop :=
      (p.abs_tendsto_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp
        (Nat.pos_of_ne_zero hn))).comp hg
    have hzero : Tendsto (fun x => |p.eval (g x)|) atTop (𝓝 0) := by
      simpa using h.abs
    exact (not_tendsto_nhds_of_tendsto_atTop habs 0) hzero

/-- A function tending to infinity with logarithmic growth satisfies no
nonzero polynomial relation with the reciprocal independent variable.
This is the contradiction used after the lowest power of `s` is divided out
in the logarithmic gap estimate, with `x = 1 / s`. -/
theorem no_bivariate_relation_of_logBound
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) {p : ℝ[X][Y]} (hp : p ≠ 0) :
    ¬ (∀ᶠ x in atTop, p.evalEval (g x) x⁻¹ = 0) := by
  intro hrel
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have hq0 : q.coeff 0 ≠ 0 := by
    simpa only [X_dvd_iff] using hq
  have hqrel : ∀ᶠ x in atTop, q.evalEval (g x) x⁻¹ = 0 := by
    filter_upwards [hrel, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    rw [hpq, evalEval_mul, evalEval_pow, evalEval_X] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (inv_ne_zero hxpos.ne'))
  have ht := bivariate_comp_logBound_div_tendsto_zero hg hlog q.divX
  have heq : (fun x => (q.coeff 0).eval (g x)) =ᶠ[atTop]
      (fun x => -(q.divX.evalEval (g x) x⁻¹ / x)) := by
    filter_upwards [hqrel] with x hx
    have hsplit := congrArg (fun p : ℝ[X][Y] => p.evalEval (g x) x⁻¹)
      q.X_mul_divX_add
    simp only [evalEval_add, evalEval_mul, evalEval_X, evalEval_C, hx] at hsplit
    rw [div_eq_mul_inv]
    nlinarith [hsplit]
  have hneg : Tendsto (fun x => -(q.divX.evalEval (g x) x⁻¹ / x)) atTop (𝓝 0) := by
    simpa using ht.neg
  exact polynomial_comp_not_tendsto_zero hg hq0 (hneg.congr' heq.symm)

end VolumePolynomials

end LogObstruction

@[expose] public section AlgebraicGerms

/-!
# Algebraic closure of eventual polynomial relations

The coefficients are polynomials in an actual real-valued base function.
Germs are used only to transport Mathlib's proved closure of algebraic elements
under addition and multiplication. Every conclusion is then converted back to
an explicit nonzero real bivariate polynomial and an eventual evaluation identity.

This gives the elimination step in the logarithmic boundary argument without
assuming quantifier elimination, a Puiseux expansion, or a resultant identity.
-/

open Filter Polynomial Asymptotics
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

/-- An actual nonzero bivariate real polynomial vanishes eventually. -/
def HasPolynomialRelation {α : Type*} (l : Filter α) (s g : α → ℝ) : Prop :=
  ∃ p : ℝ[X][Y], p ≠ 0 ∧ ∀ᶠ x in l, p.evalEval (s x) (g x) = 0

/-- Evaluation of a univariate polynomial in the base function, modulo eventual equality. -/
noncomputable def germPolynomialEvaluation {α : Type*} (l : Filter α) (s : α → ℝ) :
    ℝ[X] →+* Germ l ℝ :=
  (Germ.coeRingHom l).comp (RingHom.pi fun x => Polynomial.evalRingHom (s x))

theorem germPolynomialEvaluation_apply {α : Type*} (l : Filter α) (s : α → ℝ)
    (p : ℝ[X]) :
    germPolynomialEvaluation l s p = Germ.ofFun (fun x => p.eval (s x)) := rfl

theorem aeval_germ {α : Type*} (l : Filter α) (s g : α → ℝ) (p : ℝ[X][Y]) :
    let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
    Polynomial.aeval (Germ.ofFun g : Germ l ℝ) p =
      Germ.ofFun (fun x => p.evalEval (s x) (g x)) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  change Polynomial.aeval (Germ.ofFun g : Germ l ℝ) p =
    Germ.ofFun (fun x => p.evalEval (s x) (g x))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      change Germ.ofFun (fun x => p.evalEval (s x) (g x) + q.evalEval (s x) (g x)) = _
      congr 1
      funext x
      simp only [evalEval_add]
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      change Germ.ofFun (fun x => a.eval (s x) * g x ^ n) =
        Germ.ofFun (fun x => (monomial n a).evalEval (s x) (g x))
      congr 1
      funext x
      simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C]

theorem hasPolynomialRelation_iff_isAlgebraic {α : Type*} (l : Filter α)
    (s g : α → ℝ) :
    let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
    HasPolynomialRelation l s g ↔ IsAlgebraic ℝ[X] (Germ.ofFun g : Germ l ℝ) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  constructor
  · rintro ⟨p, hp, hrel⟩
    refine ⟨p, hp, ?_⟩
    rw [aeval_germ]
    exact Germ.coe_eq.mpr hrel
  · rintro ⟨p, hp, hrel⟩
    refine ⟨p, hp, ?_⟩
    rw [aeval_germ] at hrel
    exact Germ.coe_eq.mp hrel

namespace HasPolynomialRelation

variable {α : Type*} {l : Filter α} {s f g : α → ℝ}

theorem congr (hf : HasPolynomialRelation l s f) (hfg : f =ᶠ[l] g) :
    HasPolynomialRelation l s g := by
  obtain ⟨p, hp, hrel⟩ := hf
  refine ⟨p, hp, ?_⟩
  filter_upwards [hrel, hfg] with x hx hfgx
  simpa only [← hfgx] using hx

theorem sub (hf : HasPolynomialRelation l s f) (hg : HasPolynomialRelation l s g) :
    HasPolynomialRelation l s (fun x => f x - g x) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).sub
    ((hasPolynomialRelation_iff_isAlgebraic l s g).mp hg)

theorem mul (hf : HasPolynomialRelation l s f) (hg : HasPolynomialRelation l s g) :
    HasPolynomialRelation l s (fun x => f x * g x) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).mul
    ((hasPolynomialRelation_iff_isAlgebraic l s g).mp hg)

theorem pow (hf : HasPolynomialRelation l s f) (n : ℕ) :
    HasPolynomialRelation l s (fun x => f x ^ n) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).pow n

end HasPolynomialRelation

/-- The reciprocal of the base coordinate is algebraic wherever it is eventually nonzero. -/
theorem hasPolynomialRelation_inv {α : Type*} {l : Filter α} {s : α → ℝ}
    (hs : ∀ᶠ x in l, s x ≠ 0) :
    HasPolynomialRelation l s (fun x => (s x)⁻¹) := by
  refine ⟨C X * Y - 1, ?_, ?_⟩
  · intro hzero
    have hcoeff := congrArg (fun p : ℝ[X][Y] => p.coeff 1) hzero
    simp [Polynomial.coeff_one] at hcoeff
  · filter_upwards [hs] with x hx
    simp [evalEval_C, hx]

/-- Scaling the difference of two algebraic functions by an inverse coordinate
power produces an explicit eventual polynomial relation. -/
theorem hasPolynomialRelation_scaled_gap {α : Type*} {l : Filter α}
    {s r b : α → ℝ} (hr : HasPolynomialRelation l s r)
    (hb : HasPolynomialRelation l s b) (hs : ∀ᶠ x in l, s x ≠ 0) (n : ℕ) :
    HasPolynomialRelation l s (fun x => (r x - b x) / s x ^ n) := by
  apply ((hr.sub hb).mul ((hasPolynomialRelation_inv hs).pow n)).congr
  exact Filter.Eventually.of_forall fun x => by simp only [div_eq_mul_inv, inv_pow]

/-- A divergent function with logarithmic upper growth is transcendental over
the polynomial ring in the reciprocal independent variable. -/
theorem no_polynomialRelation_of_logBound {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) (hlog : g =O[atTop] Real.log) :
    ¬ HasPolynomialRelation atTop (fun x : ℝ => x⁻¹) g := by
  rintro ⟨p, hp, hrel⟩
  apply no_bivariate_relation_of_logBound hg hlog
    (p := Polynomial.Bivariate.swap p)
    (fun h => hp (Polynomial.Bivariate.swap.injective (by simpa using h)))
  simpa only [bivariate_eval_swap] using hrel

end VolumePolynomials

end AlgebraicGerms

@[expose] public section SemialgebraicBoundary

/-!
# Polynomial equations on semialgebraic frontiers

This elementary boundary version of the finite-sign argument avoids a
quantifier-elimination dependency. The proof extends the argument in TauCeti's
`Semialgebraic.AlgebraicDependence` in the pinned Tau Ceti release.
-/

open Filter MvPolynomial Set Topology

namespace VolumePolynomials

/-- Every frontier of a semialgebraic set is contained in a nonzero polynomial
zero set, obtained from the finite defining sign conditions. -/
theorem frontier_polynomial_relation {σ : Type*} {s : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ frontier s, eval x p = 0 := by
  classical
  obtain ⟨m, p, Φ, hpres⟩ := hs.exists_eq_setOf_sign_eval
  let I : Finset (Fin m) := Finset.univ.filter fun i => p i ≠ 0
  refine ⟨∏ i ∈ I, p i,
    Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have hzero : ∃ i ∈ I, eval x (p i) = 0 := by
    by_contra h
    have hne (i : Fin m) (hi : p i ≠ 0) : eval x (p i) ≠ 0 :=
      fun hxi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hxi⟩
    have hsign (i : Fin m) :
        ∀ᶠ y in 𝓝 x, SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
      by_cases hi : p i = 0
      · simp [hi]
      · exact ((continuousAt_sign_of_ne_zero (hne i hi)).comp
          (f := fun y : σ → ℝ => eval y (p i))
          (p i).continuous_eval.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (mem_singleton _))
    have hlocal : ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s) := by
      filter_upwards [eventually_all.mpr hsign] with y hy
      simp only [hpres, mem_ofPred_eq, funext hy]
    rw [frontier_eq_inter_compl_interior] at hx
    change x ∉ interior s ∧ x ∉ interior sᶜ at hx
    by_cases hxs : x ∈ s
    · apply hx.1
      apply mem_interior_iff_mem_nhds.mpr
      exact hlocal.mono fun _ hy => hy.mpr hxs
    · apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      exact hlocal.mono fun _ hy => by simpa only [mem_compl_iff, hy] using hxs
  obtain ⟨i, hi, hxi⟩ := hzero
  rw [map_prod]
  exact Finset.prod_eq_zero hi hxi

/-- An attained lower endpoint of a vertical fiber is a frontier point. -/
theorem fiber_minimum_mem_frontier {s : Set (Fin 2 → ℝ)} {x b : ℝ}
    (hmem : ![x, b] ∈ s)
    (hminimal : ∀ y : ℝ, ![x, y] ∈ s → b ≤ y) :
    ![x, b] ∈ frontier s := by
  apply (mem_frontier_iff_notMem_interior hmem).mpr
  intro hint
  have hcont : Continuous (fun y : ℝ => ![x, y]) := by
    fun_prop
  have hpre : b ∈ interior ((fun y : ℝ => ![x, y]) ⁻¹' s) :=
    preimage_interior_subset_interior_preimage hcont hint
  have hsub : (fun y : ℝ => ![x, y]) ⁻¹' s ⊆ Ici b := by
    intro y hy
    exact hminimal y hy
  have hbad := interior_mono hsub hpre
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hbad

end VolumePolynomials

end SemialgebraicBoundary

@[expose] public section ThresholdFrontier

/-!
# Logarithmic boundary gaps exclude semialgebraicity

This proves the obstruction to semialgebraicity directly from the finite-sign
definition of a semialgebraic set. An attained fiber minimum lies on the frontier;
a frontier satisfies a nonzero polynomial relation. The explicit comparison root
is algebraic. Algebraic closure in the ring of function germs eliminates the root,
and the logarithmic growth theorem gives a contradiction.

The actual geometric fiber minima and the two-sided gap estimate remain explicit
hypotheses. They must be supplied by the volume-polynomial normalization and
the two-sided logarithmic estimate to conclude Theorem 1.
-/

open Filter Polynomial Asymptotics Set
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

theorem hasPolynomialRelation_comparisonRoot {α : Type*} (l : Filter α) (s : α → ℝ) :
    HasPolynomialRelation l s (fun x => comparisonRoot (s x)) := by
  refine ⟨Y ^ 2 - C (1 + X) * Y + C (C (1 / 2) * X), ?_, ?_⟩
  · intro hzero
    have hcoeff := congrArg (fun p : ℝ[X][Y] => p.coeff 2) hzero
    norm_num [Polynomial.coeff_one] at hcoeff
  · apply Filter.Eventually.of_forall
    intro x
    have hquad := comparisonRoot_quadratic (s x)
    simp only [evalEval_add, evalEval_sub, evalEval_pow, evalEval_mul, evalEval_X,
      evalEval_C, eval_add, eval_one, eval_X, eval_mul, eval_C]
    nlinarith [hquad]

/-- A semialgebraic set's attained lower fiber endpoints satisfy an actual
nonzero polynomial equation on every sufficiently small positive interval. -/
theorem polynomialRelation_of_semialgebraic_minima
    {S : Set (Fin 2 → ℝ)} {b : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hS : TauCeti.IsSemialgebraic S)
    (hattain : ∀ x ∈ Ioo 0 a, ![x, b x] ∈ S)
    (hminimum : ∀ x ∈ Ioo 0 a, ∀ y : ℝ, ![x, y] ∈ S → b x ≤ y) :
    HasPolynomialRelation atTop (fun x : ℝ => x⁻¹) (fun x => b x⁻¹) := by
  obtain ⟨p, hp, hfront⟩ := frontier_polynomial_relation hS
  let q : ℝ[X][Y] := Polynomial.Bivariate.swap (twoVariableEquiv p)
  have hq : q ≠ 0 := by
    intro hqzero
    apply hp
    apply twoVariableEquiv.injective
    apply Polynomial.Bivariate.swap.injective
    simpa only [map_zero] using hqzero
  refine ⟨q, hq, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_zero.eventually (Iio_mem_nhds ha)] with x hx hxsmall
  have hxin : x⁻¹ ∈ Ioo 0 a := ⟨inv_pos.mpr hx, hxsmall⟩
  change (Polynomial.Bivariate.swap (twoVariableEquiv p)).evalEval x⁻¹ (b x⁻¹) = 0
  rw [bivariate_eval_swap, twoVariableEquiv_eval]
  exact hfront _ (fiber_minimum_mem_frontier (hattain _ hxin) (hminimum _ hxin))

/-- The exact logarithmic minimum-gap implication, with no quantifier-elimination
assumption and no semialgebraicity hypothesis about the minimum function itself. -/
theorem not_semialgebraic_of_logarithmic_minimum_gap_frontier
    {S : Set (Fin 2 → ℝ)} {b : ℝ → ℝ} {a c C : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hattain : ∀ x ∈ Ioo 0 a, ![x, b x] ∈ S)
    (hminimum : ∀ x ∈ Ioo 0 a, ∀ y : ℝ, ![x, y] ∈ S → b x ≤ y)
    (hgap : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      c * x ^ 3 * Real.log x⁻¹ ≤ comparisonRoot x - b x ∧
      comparisonRoot x - b x ≤ C * x ^ 3 * Real.log x⁻¹) :
    ¬ TauCeti.IsSemialgebraic S := by
  intro hS
  have hb := polynomialRelation_of_semialgebraic_minima ha hS hattain hminimum
  have hr := hasPolynomialRelation_comparisonRoot atTop (fun x : ℝ => x⁻¹)
  have hnz : ∀ᶠ x in atTop, (x : ℝ)⁻¹ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero hx.ne'
  have hrelation := hasPolynomialRelation_scaled_gap hr hb hnz 3
  have hbound : ∀ᶠ x in atTop,
      c * Real.log x ≤ (comparisonRoot x⁻¹ - b x⁻¹) / (x⁻¹) ^ 3 ∧
      (comparisonRoot x⁻¹ - b x⁻¹) / (x⁻¹) ^ 3 ≤ C * Real.log x := by
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hgap,
      eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hpow : 0 < (x⁻¹) ^ 3 := pow_pos (inv_pos.mpr hxpos) 3
    simp only [inv_inv] at hx
    constructor
    · apply (le_div_iff₀ hpow).mpr
      nlinarith [hx.1]
    · apply (div_le_iff₀ hpow).mpr
      nlinarith [hx.2]
  obtain ⟨hinf, hlog⟩ := growth_of_two_sided_log_bounds hc hbound
  exact no_polynomialRelation_of_logBound hinf hlog hrelation

end VolumePolynomials

end ThresholdFrontier

end Papers.HeineShephard
