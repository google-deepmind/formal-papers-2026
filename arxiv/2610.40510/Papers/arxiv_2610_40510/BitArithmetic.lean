module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitGraph

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact rational power series by bounded integer convolutions

A vector of integers and one denominator represent a rational polynomial. We compute logarithms
by the finite Mercator formula, inverses by the finite geometric sum and compositions by sums of
powers. Each convolution uses the size bound proved in `BitData`.
-/

public section

namespace Papers.arxiv_2610_40510.BitCounting

open scoped Polynomial

variable {m k : ℕ}

lemma polyMulTrunc_spec (a b : List ℤ) {P Q : ℚ[X]} {c d : ℚ}
    (ha : ∀ j ≤ m, c * (a.getD j 0 : ℚ) = P.coeff j)
    (hb : ∀ j ≤ m, d * (b.getD j 0 : ℚ) = Q.coeff j) (hk : k ≤ m) :
    c * d * ((polyMulTrunc m a b).getD k 0 : ℚ) = (P * Q).coeff k := by
  rw [polyMulTrunc, get_range_map _ _ hk, sum_range_list, Int.cast_sum, Finset.mul_sum,
    Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Int.cast_mul, ← ha i (by omega), ← hb (k - i) (by omega)]
  ring

lemma polyPow_spec (b : List ℤ) {P : ℚ[X]} {c : ℚ}
    (hb : ∀ j ≤ m, c * (b.getD j 0 : ℚ) = P.coeff j) (r : ℕ) (hk : k ≤ m) :
    c ^ r * ((polyPow m b r).getD k 0 : ℚ) = (P ^ r).coeff k := by
  induction r generalizing k with
  | zero =>
    rw [polyPow, Function.iterate_zero_apply, polyOne, get_range_map _ _ hk, pow_zero, pow_zero,
      Polynomial.coeff_one]
    split <;> simp
  | succ r ih =>
    rw [polyPow, Function.iterate_succ_apply', pow_succ', pow_succ']
    exact polyMulTrunc_spec b (polyPow m b r) hb (fun _ hj => ih hj) hk

private lemma get_tail (b : List ℤ) (j : ℕ) :
    (0 :: b.tail).getD (j + 1) 0 = b.getD (j + 1) 0 := by
  cases b <;> simp [List.getD_eq_getElem?_getD]

lemma logCoeffList_spec (b : List ℤ) (D : ℕ) (a : ℕ → ℚ)
    (h0 : a 0 = 1) (hb : ∀ j ≤ m, (D : ℚ)⁻¹ * (b.getD j 0 : ℚ) = a j) (hk : k ≤ m) :
    logCoeffList m b D k = logSeriesCoeffFrom a k := by
  let P := ∑ i ∈ Finset.range (m + 1), Polynomial.C (a i) * Polynomial.X ^ i
  have hP : ∀ i ≤ m, P.coeff i = a i := fun i hi => by
    rw [show P = _ from rfl, coeff_sum_range_C_mul_X_pow, ite_eq_left hi]
  have hP0 : P.coeff 0 = 1 := (hP 0 (Nat.zero_le _)).trans h0
  have hsub : ∀ i ≤ m, (D : ℚ)⁻¹ * ((0 :: b.tail).getD i 0 : ℚ) = (P - 1).coeff i := by
    intro i hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_one]
    cases i with
    | zero => simp [hP0, List.getD_eq_getElem?_getD]
    | succ i => rw [get_tail, hb _ hi, hP _ hi, ite_eq_right (by omega), sub_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [logCoeffList, logSeriesCoeffFrom_zero]
  have hlog : logSeriesCoeffFrom a k = logSeriesCoeff P k :=
    logSeriesCoeffFrom_congr fun i hi => (hP i (hi.trans hk)).symm
  rw [hlog, logSeriesCoeff_eq_mercator hP0 hk0 le_rfl, Polynomial.finsetSum_coeff,
    logCoeffList, sum_range_list, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [add_comm 1 r, Nat.add_sub_cancel, Polynomial.coeff_C_mul, ← polyPow_spec _ hsub _ hk]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- Coefficients of `1 - (1 - 2X)^d` for the geometric-series inverse. -/
@[expose] def hcNegDenom (d m : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun j =>
    if j = 0 then 0 else -((-2 : ℤ) ^ j * (d.choose j : ℤ))

/-- The integer coefficient vector of the reciprocal through order `m`. -/
@[expose] def hcInv (d m : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun k =>
    ((List.range (m + 1)).map fun r => (polyPow m (hcNegDenom d m) r).getD k 0).sum

/-- Coefficients of the numerator `X(1-X)^(d-1)`. -/
@[expose] def hcNum (d m : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun j =>
    if j = 0 then 0 else (-1 : ℤ) ^ (j - 1) * ((d - 1).choose (j - 1) : ℤ)

/-- Truncated series of the hardcore fugacity. -/
@[expose] def hcInner (d m : ℕ) : List ℤ := polyMulTrunc m (hcNum d m) (hcInv d m)

/-- The inner series in the fugacity change of variables in Lemma 5.9. -/
@[expose] def fugSeries (d m : ℕ) : ℕ → ℚ :=
  (truncPolyMul m
    (fun j => if j = 0 then 0 else (-1 : ℚ) ^ (j - 1) * ((d - 1).choose (j - 1) : ℚ))
    (truncSeriesInv m (fun j => (-2 : ℚ) ^ j * (d.choose j : ℚ))).val).val

private lemma hcInv_spec (d : ℕ) (hk : k ≤ m) :
    ((hcInv d m).getD k 0 : ℚ) =
      (truncSeriesInv m (fun j => (-2 : ℚ) ^ j * (d.choose j : ℚ))).val k := by
  let P := (1 + Polynomial.C (-2 : ℚ) * Polynomial.X) ^ d
  have hP : ∀ j, P.coeff j = (-2 : ℚ) ^ j * (d.choose j : ℚ) :=
    coeff_one_add_C_mul_X_pow (-2) d
  have h0 : P.coeff 0 = 1 := by rw [hP]; simp
  have hneg : ∀ j ≤ m, 1 * ((hcNegDenom d m).getD j 0 : ℚ) = (1 - P).coeff j := by
    intro j hj
    rw [hcNegDenom, get_range_map _ _ hj, Polynomial.coeff_sub, Polynomial.coeff_one, hP]
    split_ifs with he <;> simp_all only [Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast, one_mul, Int.cast_zero, zero_sub]
    subst j; simp
  let A := ∑ r ∈ Finset.range (m + 1), (1 - P) ^ r
  let B := ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((truncSeriesInv m (fun i => P.coeff i)).val j) * Polynomial.X ^ j
  have ha : Polynomial.X ^ (m + 1) ∣ A * P - 1 := by
    have hx : Polynomial.X ∣ 1 - P := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, h0]; simp
    have hmul := geom_sum_mul_neg (1 - P) (m + 1)
    rw [sub_sub_cancel] at hmul
    rw [show A * P - 1 = -((1 - P) ^ (m + 1)) by rw [show A * P = _ from hmul]; ring]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd hx _)
  have hb : Polynomial.X ^ (m + 1) ∣ P * B - 1 := truncSeriesInv_spec m P h0
  have hab : Polynomial.X ^ (m + 1) ∣ A - B := by
    rw [show A - B = (A * P - 1) * B - A * (P * B - 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  have he := Polynomial.X_pow_dvd_iff.mp hab k (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at he
  rw [hcInv, get_range_map _ _ hk, sum_range_list, Int.cast_sum]
  trans A.coeff k
  · rw [show A = _ from rfl, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa only [one_pow, one_mul] using polyPow_spec _ hneg r hk
  · dsimp only [B] at he
    rw [he, coeff_sum_range_C_mul_X_pow, ite_eq_left hk]
    simp_rw [hP]

lemma hcInner_spec (d : ℕ) (hk : k ≤ m) :
    ((hcInner d m).getD k 0 : ℚ) = fugSeries d m k := by
  rw [hcInner, polyMulTrunc, get_range_map _ _ hk, sum_range_list, Int.cast_sum,
    fugSeries, truncPolyMul]
  simp only [hk, ↓reduceIte]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [Int.cast_mul, hcInv_spec d (by omega), hcNum, get_range_map _ _ (by omega)]
  split <;> simp

/-- Evaluate a truncated composition by summing exact powers of the integer numerator. -/
@[expose] def composeCoeff (m : ℕ) (a : List ℚ) (b : List ℤ) (D k : ℕ) : ℚ :=
  ((List.range m).map fun i => a.getD (i + 1) 0 *
    ((D : ℚ)⁻¹ ^ (i + 1) * ((polyPow m b (i + 1)).getD k 0 : ℚ))).sum

lemma composeCoeff_spec (a : List ℚ) (b : List ℤ) (D : ℕ) (f : ℕ → ℚ) (P : ℚ[X])
    (ha : ∀ j ≤ m, a.getD j 0 = f j)
    (hb : ∀ j ≤ m, (D : ℚ)⁻¹ * (b.getD j 0 : ℚ) = P.coeff j) (hk : k ≤ m) :
    composeCoeff m a b D k = (truncSeriesComp m f (fun j => P.coeff j)).val k := by
  rw [(truncSeriesComp_spec m f P).1 k hk, Polynomial.finsetSum_coeff,
    composeCoeff, sum_range_list, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [add_comm 1 i, Polynomial.coeff_C_mul, ha _ (by omega), polyPow_spec _ hb _ hk]

lemma composeCoeff_hc (d : ℕ) (a : List ℚ) (f : ℕ → ℚ)
    (ha : ∀ j ≤ m, a.getD j 0 = f j) (hk : k ≤ m) :
    composeCoeff m a (hcInner d m) 1 k = (truncSeriesComp m f (fugSeries d m)).val k := by
  let P := ∑ i ∈ Finset.range (m + 1), Polynomial.C (fugSeries d m i) * Polynomial.X ^ i
  have hP : (fun j => P.coeff j) = fugSeries d m := by
    funext j
    dsimp only [P]
    rw [coeff_sum_range_C_mul_X_pow]
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj]
    · simp [fugSeries, truncPolyMul, hj]
  have hb : ∀ j ≤ m, ((1 : ℕ) : ℚ)⁻¹ * ((hcInner d m).getD j 0 : ℚ) = P.coeff j := by
    intro j hj
    rw [hcInner_spec d hj, ← congrFun hP j]
    simp
  have h := composeCoeff_spec a _ 1 f P ha hb hk
  rwa [hP] at h

end Papers.arxiv_2610_40510.BitCounting
