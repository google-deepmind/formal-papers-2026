module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2610_40510.BitGraph
public import Papers.arxiv_2610_40510.RationalSleeve
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing the finite interpolation data

The coefficients of the rescaled, normalized map are proportional to
`((D-1)/D)^(2j) / j`. Multiplying by `D^(2D) D!` clears all denominators
at once. Their sum after clearing is the common denominator of the normalized
coefficients. The Taylor multiplier uses only the binary size of an integer.
All these data are computed once for a fixed parameter interval.
-/

public section
namespace Papers.arxiv_2610_40510.BitCounting

open RationalSleeve

/-- Finite data for one algorithm. The entries represent a polynomial in ascending powers. -/
structure Plan where
  /-- Multiplier for the binary length used to select the Taylor degree. -/
  factor : ℕ
  /-- Numerators of the coefficients of the change of variable. -/
  numerators : List ℤ
  /-- Common denominator of those coefficients. -/
  denominator : ℕ

/-- Precision computed from the binary accuracy. -/
@[expose] def precision (ε : ℚ) : ℕ := ⌈1 / ε⌉₊

/-- Integer weight of term `j`, with `F = D!` shared across terms. -/
@[expose] def termWeight (D F j : ℕ) : ℕ :=
  ((D - 1) ^ j * D ^ (D - j)) ^ 2 * (F / j)

/-- Upper bound for the prefactor inside the logarithm in the degree rule. -/
@[expose] def degreePrefactor (k : ℕ) : ℕ :=
  max (4 * order k * order k) (4 * (1 + k))

/-- Multiplier for the binary length of the degree bound times the precision. -/
@[expose] def degreeFactor (k : ℕ) : ℕ := order k * ((degreePrefactor k).size + 1)

/-- Executable constructor for integer reciprocal-width bound `k`. -/
@[expose] def makePlan (k : ℕ) : Plan :=
  let D := order k
  let F := D.factorial
  let b := (List.range (D + 1)).map (termWeight D F)
  ⟨degreeFactor k, b.map Int.ofNat, b.sum⟩

/-- The same constructor taking a positive rational lower bound on the width. -/
@[expose] def rationalPlan (η : ℚ) : Plan := makePlan (precision η)

lemma index_cast (η : ℚ) : index (η : ℝ) = precision η := by
  apply le_antisymm
  · rw [index, Nat.ceil_le]
    exact_mod_cast (Nat.le_ceil (1 / η))
  · rw [precision, Nat.ceil_le]
    have h : 1 / (η : ℝ) ≤ (index (η : ℝ) : ℝ) := Nat.le_ceil _
    exact_mod_cast h

private lemma termWeight_eq {D : ℕ} (hD : 2 ≤ D) {j : ℕ} (hj : j ≤ D) :
    (termWeight D D.factorial j : ℚ) =
      ((D : ℚ) ^ D) ^ 2 * D.factorial * (term D j * point D ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp [termWeight, term]
  have hD0 : (D : ℚ) ≠ 0 := by positivity
  have ht : point D = ((D : ℚ) - 1) / (D : ℚ) := by
    rw [point, sub_div, div_self hD0]
  have hp : (D : ℚ) ^ D = (D : ℚ) ^ j * (D : ℚ) ^ (D - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [termWeight, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, Nat.cast_div (Nat.dvd_factorial hj' hj)
      (by positivity), term, ht, div_pow, hp]
  field_simp

private lemma plan_denom (k : ℕ) :
    ((makePlan k).denominator : ℚ) =
      ((order k : ℚ) ^ (order k)) ^ 2 * (order k).factorial * height (order k) := by
  simp only [makePlan, height, sum_range_list, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hj =>
    termWeight_eq (order_ge k) (Finset.mem_range_succ_iff.mp hj)

theorem makePlan_denom_pos (k : ℕ) : 0 < (makePlan k).denominator := by
  have hD := order_ge k
  have hH : 0 < height (order k) := Rat.cast_pos.mp
    (lt_of_le_of_lt (by positivity) (height_gt k))
  have hf := Nat.factorial_pos (order k)
  suffices (0 : ℚ) < (makePlan k).denominator by exact_mod_cast this
  rw [plan_denom]
  positivity

private lemma plan_num {k j : ℕ} (hj : j ≤ order k) :
    ((makePlan k).numerators.getD j 0 : ℚ) = (termWeight (order k) (order k).factorial j : ℚ) := by
  simp only [makePlan, List.map_map, get_range_map _ _ hj, Function.comp_apply,
    Int.ofNat_eq_natCast, Int.cast_natCast]

/-- Every coefficient read by the counting program equals the analytic one. -/
theorem makePlan_coeff (δ : ℝ) (j : ℕ) :
    let p := makePlan (index δ)
    (p.denominator : ℚ)⁻¹ * (p.numerators.getD j 0 : ℚ) = (changePoly δ).coeff j := by
  dsimp only
  rw [changePoly_coeff, coeff, deg]
  split
  next hj =>
    have hD := order_ge (index δ)
    have hH : 0 < height (order (index δ)) := Rat.cast_pos.mp (height_pos δ)
    have hf := Nat.factorial_pos (order (index δ))
    rw [plan_num hj, plan_denom, termWeight_eq hD hj]
    field_simp
  next hj =>
    rw [List.getD_eq_default _ _ (by simp [makePlan]; omega)]
    simp

end Papers.arxiv_2610_40510.BitCounting
