module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BetheVariation
public import Papers.arxiv_2610_40510.ColorEntropySplit
public import Papers.arxiv_2610_40510.ColorKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates of the coloring message law

The law is allowed to be asymmetric. Only its mean is prescribed. Each row of the
rescaled second moment is a probability vector, with diagonal entry close to one
precisely for the colors whose messages are nearly deterministic.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

/-- A probability vector on the colors. -/
abbrev Msg (q : ℕ) := Simplex (Fin q)

/-- Probability law of a coloring message. -/
abbrev Law (q : ℕ) := ProbabilityMeasure (Msg q)

/-- The only constraint on the message law is the uniform barycenter. -/
abbrev Balanced {q : ℕ} (ν : Law q) : Prop :=
  ν ∈ CavityMessageDist (fun _ => 1 / (q : ℝ))

variable {q : ℕ} {ν : Law q}

lemma coord_cts (a : Fin q) : Continuous fun x : Msg q => x.1 a :=
  (continuous_apply a).comp continuous_subtype_val

lemma coord_mul_cts (a b : Fin q) : Continuous fun x : Msg q => x.1 a * x.1 b :=
  (coord_cts a).mul (coord_cts b)

lemma coord_le (x : Msg q) (a : Fin q) : x.1 a ≤ 1 :=
  (single_le_sum (fun b _ => x.2.1 b) (mem_univ a)).trans_eq x.2.2

lemma mean_coord (hν : Balanced ν) (a : Fin q) :
    ∫ x : Msg q, x.1 a ∂(ν : Measure (Msg q)) = 1 / (q : ℝ) := hν a

/-- Normalizing factor for one proper-coloring constraint. -/
@[expose] noncomputable def c (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) - 1)

/-- Edge entropy at a completely deterministic message, in units of `1/(q-1)`. -/
@[expose] noncomputable def H (q : ℕ) : ℝ := ((q : ℝ) - 1) * Real.log (c q)

lemma q_ge_two (hq : 2 ≤ q) : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq

lemma q_sub_pos (hq : 2 ≤ q) : 0 < (q : ℝ) - 1 := by linarith [q_ge_two hq]

lemma c_bounds (hq : 2 ≤ q) : 1 ≤ c q ∧ c q ≤ 2 := by
  have h := q_sub_pos hq
  rw [c, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith [q_ge_two hq]

lemma c_pos (hq : 2 ≤ q) : 0 < c q := zero_lt_one.trans_le (c_bounds hq).1

lemma c_inv (hq : 2 ≤ q) : (c q)⁻¹ = 1 - 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by positivity
  rw [c, inv_div]
  field_simp

lemma f_base (hq : 2 ≤ q) : f (1 / (q : ℝ)) = 1 - H q := by
  have hq0 : (0 : ℝ) < q := by positivity
  rw [f, g, ← c_inv hq, Real.log_inv, c_inv hq, H]
  field_simp
  ring

/-- Row of the scaled second moment, `q E[X_a X_b]`. -/
@[expose] noncomputable def row (ν : Law q) (a b : Fin q) : ℝ :=
  q * ∫ x : Msg q, x.1 a * x.1 b ∂(ν : Measure (Msg q))

/-- Centered row entries. -/
@[expose] noncomputable def p (ν : Law q) (a b : Fin q) : ℝ := row ν a b - 1 / (q : ℝ)

/-- Squared distance of a row from uniform. -/
@[expose] noncomputable def spread (ν : Law q) (a : Fin q) : ℝ := ∑ b, p ν a b ^ 2

/-- Root mean square deficit of the diagonal second moment. -/
@[expose] noncomputable def z (ν : Law q) (a : Fin q) : ℝ := Real.sqrt (1 - row ν a a)

/-- Coordinate contribution to the one-message entropy. -/
@[expose] noncomputable def theta (ν : Law q) (a : Fin q) : ℝ :=
  q * (∫ x : Msg q, g (x.1 a) ∂(ν : Measure (Msg q))) - f (1 / (q : ℝ))

lemma row_nonneg (ν : Law q) (a b : Fin q) : 0 ≤ row ν a b :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => mul_nonneg (x.2.1 a) (x.2.1 b))

lemma row_sum (hν : Balanced ν) (a : Fin q) : ∑ b, row ν a b = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  rw [show ∑ b, row ν a b = q * ∫ x : Msg q, ∑ b, x.1 a * x.1 b ∂(ν : Measure (Msg q)) by
    rw [integral_finsetSum _ fun b _ => int_cts (coord_mul_cts a b)]
    exact (mul_sum _ _ _).symm]
  simp only [← mul_sum, fun x : Msg q => x.2.2, mul_one, mean_coord hν,
    mul_one_div_cancel hq0]

lemma row_le (hν : Balanced ν) (a b : Fin q) : row ν a b ≤ 1 :=
  (single_le_sum (fun j _ => row_nonneg ν a j) (mem_univ b)).trans_eq (row_sum hν a)

lemma row_off (hν : Balanced ν) {a b : Fin q} (hab : a ≠ b) :
    row ν a b ≤ 1 - row ν a a := by
  rw [le_sub_iff_add_le, ← sum_pair hab.symm]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => row_nonneg ν a j).trans_eq
    (row_sum hν a)

lemma p_sum (hν : Balanced ν) (a : Fin q) : ∑ b, p ν a b = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  simp only [p, sum_sub_distrib, row_sum hν, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hq0, sub_self]

lemma spread_eq (hν : Balanced ν) (a : Fin q) :
    ∑ b, row ν a b ^ 2 = 1 / (q : ℝ) + spread ν a := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  simp only [spread, p, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    row_sum hν, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma spread_bounds (hν : Balanced ν) (a : Fin q) :
    0 ≤ spread ν a ∧ spread ν a ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have h : ∑ b, row ν a b ^ 2 ≤ 1 :=
    (sum_le_sum fun b _ => sq_le (row_nonneg ν a b) (row_le hν a b)).trans_eq (row_sum hν a)
  rw [spread_eq hν a] at h
  exact le_trans (le_add_of_nonneg_left (by positivity)) h

lemma z_nonneg (ν : Law q) (a : Fin q) : 0 ≤ z ν a := Real.sqrt_nonneg _

lemma z_sq (hν : Balanced ν) (a : Fin q) : z ν a ^ 2 = 1 - row ν a a :=
  Real.sq_sqrt (sub_nonneg.mpr (row_le hν a a))

lemma z_le (hν : Balanced ν) (a : Fin q) : z ν a ≤ 1 := by
  nlinarith [z_sq hν a, row_nonneg ν a a]

lemma coord_deficit (hν : Balanced ν) (a : Fin q) :
    q * (∫ x : Msg q, x.1 a * (1 - x.1 a) ∂(ν : Measure (Msg q))) = z ν a ^ 2 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  simp only [mul_sub, mul_one]
  rw [integral_sub (int_cts (coord_cts a)) (int_cts (coord_mul_cts a a)),
    mean_coord hν, mul_sub, mul_one_div_cancel hq0, z_sq hν]
  rfl

/-- A color with near-maximal second moment has little mass at intermediate probabilities. -/
lemma coord_sqrt_deficit (hν : Balanced ν) (a : Fin q) :
    q * (∫ x : Msg q, x.1 a * Real.sqrt (1 - x.1 a) ∂(ν : Measure (Msg q))) ≤ z ν a := by
  let A (x : Msg q) := x.1 a * Real.sqrt (1 - x.1 a)
  let B (x : Msg q) := x.1 a * (1 - x.1 a)
  have ha : Continuous A := (coord_cts a).mul (continuous_const.sub (coord_cts a)).sqrt
  have hb : Continuous B := (coord_cts a).mul (continuous_const.sub (coord_cts a))
  let t := q * ∫ x, A x ∂(ν : Measure (Msg q))
  have h (x : Msg q) : 2 * t * A x ≤ B x + t ^ 2 * x.1 a := by
    have h1 := mul_nonneg (x.2.1 a) (sq_nonneg (Real.sqrt (1 - x.1 a) - t))
    rw [sub_sq, Real.sq_sqrt (sub_nonneg.mpr (coord_le x a))] at h1
    unfold A B; linarith only [h1]
  have hint : (∫ x, 2 * t * A x ∂(ν : Measure (Msg q))) ≤
      ∫ x, B x + t ^ 2 * x.1 a ∂(ν : Measure (Msg q)) :=
    integral_mono ((int_cts ha).const_mul _) ((int_cts hb).add
      ((int_cts (coord_cts a)).const_mul _)) h
  rw [integral_const_mul, integral_add (int_cts hb) ((int_cts (coord_cts a)).const_mul _),
    integral_const_mul, mean_coord hν] at hint
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  have hh : 2 * t * t ≤ z ν a ^ 2 + t ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    rw [mul_add, mul_left_comm (q : ℝ) (t ^ 2), mul_one_div_cancel hq0,
      mul_one, mul_left_comm (q : ℝ) (2 * t)] at hh
    rw [← coord_deficit hν]; exact hh
  change t ≤ z ν a
  nlinarith [z_nonneg ν a]

end Papers.arxiv_2610_40510.ColorEntropy
