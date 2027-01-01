module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import PaperLib.Analysis.Complex.ZeroFreePoly.Neighborhood
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A change of variables with computable rational coefficients

An integer upper bound `k` on the reciprocal width fixes `D = 2^(8k+3)` and
`r = 1-1/D`. Truncating `-log(1-rw)` at degree `D` costs at most one on the
closed unit disk. At `w = r` this truncated series exceeds `5k`. Its image
lies within distance five of the real segment from zero to this value,
so normalization yields the required neighborhood of the unit interval.
-/

public section
namespace Papers.arxiv_2610_40510.RationalSleeve

open Finset Polynomial

/-- Sufficient degree and radial scale at reciprocal width `k`. -/
@[expose] def order (k : ℕ) : ℕ := 2 ^ (8 * k + 3)

/-- Rational preimage of the end of the interval. -/
@[expose] def point (D : ℕ) : ℚ := 1 - 1 / (D : ℚ)

/-- Unnormalized Taylor coefficients, with the zero coefficient given by `0⁻¹ = 0`. -/
@[expose] def term (D j : ℕ) : ℚ := point D ^ j / j

/-- Value of the unnormalized polynomial at the rational target. -/
@[expose] def height (D : ℕ) : ℚ :=
  ((List.range (D + 1)).map fun j => term D j * point D ^ j).sum

/-- Coefficients after both normalization and rescaling. -/
@[expose] def coeff (D j : ℕ) : ℚ :=
  if j ≤ D then (height D)⁻¹ * (term D j * point D ^ j) else 0

/-- Polynomial used to prove the mapping property. -/
@[expose] noncomputable def raw (D : ℕ) : ℚ[X] :=
  ∑ j ∈ range (D + 1), C (term D j) * X ^ j

lemma order_ge (k : ℕ) : 2 ≤ order k := by
  exact (le_of_eq (pow_one (2 : ℕ)).symm).trans
    (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ 8 * k + 3))

lemma point_bounds {D : ℕ} (hD : 2 ≤ D) : 0 < (point D : ℝ) ∧ (point D : ℝ) < 1 := by
  have h : (1 : ℝ) < D := by exact_mod_cast (show 1 < D from hD)
  unfold point
  push_cast
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr h), sub_lt_self _ (by positivity)⟩

lemma one_sub_point (D : ℕ) : 1 - (point D : ℝ) = (D : ℝ)⁻¹ := by
  simp [point, one_div]

lemma raw_point (D : ℕ) : (raw D).eval (point D) = height D := by
  rw [height, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, raw, eval_finsetSum]
  simp

private lemma raw_eval (D : ℕ) (w : ℂ) :
    ((raw D).map (algebraMap ℚ ℂ)).eval w =
      -Complex.logTaylor (D + 1) (-((point D : ℂ) * w)) := by
  simp only [raw, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Complex.logTaylor, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [term, map_div₀, map_pow, map_natCast, eq_ratCast,
    ← neg_one_mul ((point D : ℂ) * w), mul_pow, pow_succ (-1 : ℂ) j]
  rw [show (-1 : ℂ) ^ j * -1 * ((-1) ^ j * ((point D : ℂ) ^ j * w ^ j)) =
    -((-1 : ℂ) ^ j * (-1) ^ j) * ((point D : ℂ) ^ j * w ^ j) by ring,
    ← mul_pow, neg_one_mul, neg_neg, one_pow]
  ring

private lemma log_error {D : ℕ} (hD : 2 ≤ D) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖((raw D).map (algebraMap ℚ ℂ)).eval w - -Complex.log (1 - (point D : ℂ) * w)‖ ≤ 1 := by
  obtain ⟨hr, hr1⟩ := point_bounds hD
  have hw' : ‖-((point D : ℂ) * w)‖ ≤ (point D : ℝ) := by
    rw [norm_neg, norm_mul, Complex.norm_ratCast, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hw
  have hlt := hw'.trans_lt hr1
  have hu : (1 - ‖-((point D : ℂ) * w)‖)⁻¹ ≤ (D : ℝ) := by
    rw [← inv_inv (D : ℝ), ← one_sub_point]
    exact inv_anti₀ (sub_pos.mpr hr1) (sub_le_sub_left hw' 1)
  rw [raw_eval, neg_sub_neg, sub_eq_add_neg (1 : ℂ)]
  refine (Complex.norm_log_sub_logTaylor_le D hlt).trans ?_
  rw [div_le_iff₀ (by positivity), one_mul]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
    (pow_le_one₀ (norm_nonneg _) hlt.le)).trans (hu.trans (le_add_of_nonneg_right zero_le_one))

private lemma height_lower {D : ℕ} (hD : 2 ≤ D) : Real.log D - 2 ≤ (height D : ℝ) := by
  obtain ⟨hr, hr1⟩ := point_bounds hD
  have hD' : 0 < (D : ℝ) := by positivity
  have ht : ‖(point D : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_ratCast, abs_of_pos hr]
    exact hr1.le
  have he := log_error hD ht
  have hv : ((raw D).map (algebraMap ℚ ℂ)).eval (point D : ℂ) = (height D : ℂ) := by
    simpa only [eq_ratCast, raw_point] using
      eval_map_apply (p := raw D) (algebraMap ℚ ℂ) (point D)
  rw [hv] at he
  have hr2 : 0 < 1 - (point D : ℝ) * point D := by nlinarith
  have hv' : ‖1 - (point D : ℂ) * point D‖ = 1 - (point D : ℝ) * point D := by
    rw [← abs_of_pos hr2, ← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  have hle := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re, Complex.ratCast_re, Complex.neg_re, Complex.log_re, hv'] at hle
  have hlog : Real.log (1 - (point D : ℝ) * point D) ≤ Real.log 2 - Real.log D := by
    rw [← Real.log_div (by norm_num) hD'.ne']
    apply Real.log_le_log hr2
    rw [div_eq_mul_inv, ← one_sub_point]
    nlinarith [sq_nonneg (1 - (point D : ℝ))]
  linarith [(abs_le.mp hle).1, Real.log_two_lt_d9]

lemma height_gt (k : ℕ) : 5 * (k : ℝ) < (height (order k) : ℝ) := by
  have hlog : Real.log (order k : ℝ) = (8 * (k : ℝ) + 3) * Real.log 2 := by
    rw [order, Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  refine lt_of_lt_of_le ?_ (height_lower (order_ge k))
  rw [hlog]
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]

private lemma log_bounds {D : ℕ} (hD : 2 ≤ D) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    let z := -Complex.log (1 - (point D : ℂ) * w)
    (-1 : ℝ) ≤ z.re ∧ z.re ≤ (height D : ℝ) + 2 ∧ |z.im| ≤ 2 := by
  obtain ⟨hr, hr1⟩ := point_bounds hD
  have hw' : ‖(point D : ℂ) * w‖ ≤ (point D : ℝ) := by
    rw [norm_mul, Complex.norm_ratCast, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hw
  let v := 1 - (point D : ℂ) * w
  have hv : (D : ℝ)⁻¹ ≤ ‖v‖ := by
    rw [← one_sub_point]
    exact (sub_le_sub_left hw' 1).trans
      ((norm_one (α := ℂ)) ▸ norm_sub_norm_le (1 : ℂ) ((point D : ℂ) * w))
  have hv' : ‖v‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have ha := Real.log_le_log (by positivity) hv
  have hb := Real.log_le_log ((by positivity : 0 < (D : ℝ)⁻¹).trans_le hv) hv'
  rw [Real.log_inv] at ha
  have hc : 0 ≤ v.re := by
    rw [show v = _ from rfl, Complex.sub_re, Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (hw'.trans hr1.le))
  change -1 ≤ (-Complex.log v).re ∧ _ ∧ _
  simp only [Complex.neg_re, Complex.log_re, Complex.neg_im, Complex.log_im, abs_neg]
  exact ⟨by linarith [Real.log_two_lt_d9], by linarith [height_lower hD],
    (Complex.abs_arg_le_pi_div_two_iff.mpr hc).trans (by linarith [Real.pi_lt_four])⟩

private lemma segment {H : ℝ} (hH : 0 ≤ H) {z : ℂ}
    (hz : -1 ≤ z.re ∧ z.re ≤ H + 2 ∧ |z.im| ≤ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ ‖z - (t : ℂ)‖ ≤ 4 := by
  let t := min (max z.re 0) H
  have h : |z.re - t| ≤ 2 := by
    rcases hz with ⟨hl, hu, _⟩
    unfold t
    rcases le_total z.re 0 with h | h
    · rw [max_eq_right h, min_eq_left hH, sub_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_left h]
    rcases le_total z.re H with h' | h'
    · rw [min_eq_left h', sub_self, abs_zero]; norm_num
    rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  refine ⟨t, le_min (le_max_right _ _) hH, min_le_right _ _, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  linarith [hz.2.2]

/-- Reciprocal-width index. It can be chosen directly from a rational lower bound. -/
@[expose] noncomputable def index (δ : ℝ) : ℕ := ⌈1 / δ⌉₊

/-- Degree of the change of variables at a specified sleeve width. -/
@[expose] noncomputable def deg (δ : ℝ) : ℕ := order (index δ)

/-- Radial scale governing the Taylor estimate. -/
@[expose] noncomputable def scale (δ : ℝ) : ℕ := deg δ

/-- Target point for the analytic interpolation argument. -/
@[expose] noncomputable def target (δ : ℝ) : ℚ := point (deg δ)

/-- Rational polynomial from the disk to the interval neighborhood. -/
@[expose] noncomputable def poly (δ : ℝ) : ℚ[X] := C (height (deg δ))⁻¹ * raw (deg δ)

lemma scale_ge (δ : ℝ) : 2 ≤ scale δ := order_ge _

lemma deg_pos (δ : ℝ) : 0 < deg δ := lt_of_lt_of_le (by decide : 0 < 2) (order_ge _)

lemma scale_pos (δ : ℝ) : 0 < scale δ := deg_pos _

lemma target_pos (δ : ℝ) : 0 < (target δ : ℝ) := (point_bounds (order_ge _)).1

lemma target_lt_one (δ : ℝ) : (target δ : ℝ) < 1 := (point_bounds (order_ge _)).2

lemma one_sub_target_ge (δ : ℝ) : (scale δ : ℝ)⁻¹ ≤ 1 - (target δ : ℝ) :=
  (one_sub_point _).symm.le

lemma height_pos (δ : ℝ) : 0 < (height (deg δ) : ℝ) :=
  lt_of_le_of_lt (by positivity) (height_gt (index δ))

lemma poly_eval_zero (δ : ℝ) : (poly δ).eval 0 = 0 := by
  simp only [poly, raw, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
  rw [sum_eq_zero, mul_zero]
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [term]
  rw [zero_pow hj.ne', mul_zero]

lemma poly_eval_target (δ : ℝ) : (poly δ).eval (target δ) = 1 := by
  rw [poly, target, eval_mul, eval_C, raw_point, inv_mul_cancel₀]
  exact_mod_cast (height_pos δ).ne'

lemma poly_natDegree_le (δ : ℝ) : (poly δ).natDegree ≤ deg δ := by
  rw [poly]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, raw]
  exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
    natDegree_mul_le.trans (by simpa using mem_range_succ_iff.mp hj)

lemma poly_mapsTo {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ((poly δ).map (algebraMap ℚ ℂ)).eval w ∈ Complex.unitIntervalNbhd δ := by
  let D := deg δ
  have hD : 2 ≤ D := order_ge _
  have hH : 0 < (height D : ℝ) := height_pos _
  have hh : 5 / (height D : ℝ) < δ := by
    have hk : 1 / δ ≤ (index δ : ℝ) := Nat.le_ceil _
    have hv : 5 / δ < (height D : ℝ) := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left hk (by norm_num)).trans_lt (height_gt (index δ))
    rwa [div_lt_iff₀ hH, mul_comm, ← div_lt_iff₀ hδ]
  obtain ⟨t, ht, ht', he⟩ := segment hH.le (log_bounds hD hw)
  have hd : ‖((raw D).map (algebraMap ℚ ℂ)).eval w - (t : ℂ)‖ ≤ 5 :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (log_error hD hw) he).trans (by norm_num))
  have htI := Complex.ofReal_mem_unitInterval
    (show t / (height D : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by positivity, (div_le_one hH).mpr ht'⟩)
  refine (Metric.infDist_le_dist_of_mem htI).trans_lt ?_
  rw [dist_eq_norm, poly, Polynomial.map_mul, map_C, eval_mul, eval_C, map_inv₀, eq_ratCast,
    Complex.ofReal_div, Complex.ofReal_ratCast, div_eq_inv_mul, ← mul_sub, norm_mul, norm_inv,
    Complex.norm_ratCast, abs_of_pos hH, ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right hd hH.le).trans_lt hh

/-- Polynomial applied to the argument of the original truncated series. -/
@[expose] noncomputable def changePoly (δ : ℝ) : ℚ[X] :=
  (poly δ).comp (C (target δ) * X)

/-- The computed rational coefficients agree with the analytic substitution,
including the constant coefficient and indices beyond the degree. -/
theorem changePoly_coeff (δ : ℝ) (i : ℕ) :
    (changePoly δ).coeff i = coeff (deg δ) i := by
  rw [changePoly, poly, mul_comp, C_comp, coeff_C_mul, raw, Polynomial.sum_comp,
    finsetSum_coeff]
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range_succ_iff, target, coeff]

end Papers.arxiv_2610_40510.RationalSleeve
