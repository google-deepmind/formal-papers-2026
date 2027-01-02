/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.real_clifford_fierz_crossing.CliffordGenerators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Finite binomial bounds and the `N = 2` minor

The numerical comparisons below are inequalities in `ℕ` at finite exponents. They do
not identify entropy constants or establish comparisons of asymptotic rates.

For `s ≤ m`, the row and column binomial sums have product `P` satisfying
`9 * 27^m * P ≤ 16 * 256^m`. For `1 ≤ m` we also obtain `P < 12^m` and
`(Nat.choose (2*m+1) (m/2))^2 * 27^m < 256^m`. The names `cliffordRowRank` and
`cliffordColRank` denote the sums; applying the bounds to ranks requires bounds on
those ranks, as in `clifford_rank_sum_bound`.

Over any commutative ring, a specified submatrix of the `N = 2` column cut has
determinant `-1` and an explicit two-sided inverse. We also prove vanishing of the
`3 × 3` minors of a Kronecker product when either `2 × 2` factor has determinant zero.
The final section checks two roots of unity. The operator argument is in `CliffordClockShift`.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordEntropyRate

open Papers.real_clifford_fierz_crossing.CliffordGenerators
open scoped Matrix

/-! ### 1. Integer power comparisons -/

theorem two_pow_8_eq_256_and_three_pow_3_eq_27 : 2 ^ 8 = 256 ∧ 3 ^ 3 = 27 :=
  ⟨rfl, rfl⟩

theorem nat_256_lt_27_mul_12 : 256 < 27 * 12 := by
  decide

theorem pow_256_lt_pow_27_mul_12 (m : Nat) (hm : 1 ≤ m) :
    256 ^ m < (27 * 12) ^ m :=
  Nat.pow_lt_pow_left nat_256_lt_27_mul_12 (Nat.ne_of_gt hm)

theorem sq_662_and_cube_256_bounds :
    662 ^ 2 < 112 ^ 2 * 35 ∧
    256 ^ 3 < 27 ^ 3 * 924 ∧
    256 ^ 3 < 27 ^ 3 * 1586 := by
  decide

theorem pow_cube_256_lt_pow_cube_27_mul_1586 (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 3) ^ m < (27 ^ 3 * 1586) ^ m :=
  Nat.pow_lt_pow_left sq_662_and_cube_256_bounds.2.2 (Nat.ne_of_gt hm)

theorem two_pow_19_sq_436_and_seven_pow_13_bounds :
    2 ^ 19 < 27 ^ 4 ∧
    436 ^ 2 < 84 ^ 2 * 27 ∧
    7 ^ 13 < 985 ^ 4 := by
  decide

theorem pow_cube_256_lt_pow_cube_27_mul_1792 (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 3) ^ m < (27 ^ 3 * 1792) ^ m :=
  Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hm)

theorem pow_cube_256_lt_pow_cube_27_mul_2048 (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 3) ^ m < (27 ^ 3 * 2048) ^ m :=
  Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hm)

theorem pow_sq_256_lt_pow_sq_27_mul_128 (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 2) ^ m < (27 ^ 2 * 128) ^ m :=
  Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hm)

theorem bounds_29_sq_29_mul_5_27_pow_10_and_two_pow_19 :
    8 * 10 ^ 2 < 29 ^ 2 ∧
    29 * 5 < 4 * 40 ∧
    27 ^ 10 < 2 ^ 48 ∧
    2 ^ 19 < 27 ^ 4 := by
  decide

/-! ### 2. Bounds on binomial coefficients and their partial sums -/

/-- Sum of the first `t + 1` entries of row `n` of Pascal's triangle. -/
def sumBinom (n t : Nat) : Nat :=
  ∑ k ∈ Finset.range (t + 1), Nat.choose n k

/-- The row-cut binomial sum through index `m - s`. -/
def cliffordRowRank (m s : Nat) : Nat :=
  sumBinom (2 * m + 1) (m - s)

/-- The column-cut binomial sum through index `s`. -/
def cliffordColRank (m s : Nat) : Nat :=
  sumBinom (2 * m + 1) s

/-- Transfer bounds on two natural numbers to a bound on their product. -/
theorem clifford_rank_sum_bound (m s r c : Nat)
    (hr : r ≤ cliffordRowRank m s) (hc : c ≤ cliffordColRank m s) :
    r * c ≤ cliffordRowRank m s * cliffordColRank m s :=
  Nat.mul_le_mul hr hc

/-- Bound each weight in the partial sum by its counterpart in the expansion of `(1 + 3)^n`. -/
theorem sumBinom_chernoff_three_four (n t : Nat) (ht : t ≤ n) :
    3 ^ (n - t) * sumBinom n t ≤ 4 ^ n := by
  rw [sumBinom, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range (t + 1), 3 ^ (n - k) * Nat.choose n k := by
      refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ ?_
      have hkt := Finset.mem_range.mp hk
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ k ∈ Finset.range (n + 1), 3 ^ (n - k) * Nat.choose n k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ht))
    _ = 4 ^ n := by simpa using (add_pow (1 : Nat) 3 n).symm

/-- The exponents of `3` in the two partial-sum bounds add to `2 + 3 * m`. -/
theorem clifford_universal_entropy_product_bound (m s : Nat) (hs : s ≤ m) :
    9 * 27 ^ m * (cliffordRowRank m s * cliffordColRank m s) ≤ 16 * 256 ^ m := by
  have h := Nat.mul_le_mul (sumBinom_chernoff_three_four (2 * m + 1) (m - s) (by omega))
    (sumBinom_chernoff_three_four (2 * m + 1) s (by omega))
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add,
    show 2 * m + 1 - (m - s) + (2 * m + 1 - s) = 2 + 3 * m by omega,
    show 2 * m + 1 + (2 * m + 1) = 2 + 4 * m by omega,
    pow_add, pow_mul, pow_add, pow_mul] at h
  exact h

/-- Transfer a numerical base comparison to the binomial product at width `d * m`.
The factor `16 / 9` in the finite Chernoff bound is retained, with denominators cleared. -/
theorem clifford_rank_product_scaled_lt (d m s B : Nat) (hs : s ≤ d * m)
    (h : (256 ^ d) ^ m < (27 ^ d * B) ^ m) :
    9 * (cliffordRowRank (d * m) s * cliffordColRank (d * m) s) < 16 * B ^ m := by
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 27 ^ (d * m))
  rw [mul_left_comm _ 9, ← mul_assoc, mul_left_comm _ 16]
  exact (clifford_universal_entropy_product_bound (d * m) s hs).trans_lt
    (Nat.mul_lt_mul_of_pos_left h (by decide))

/-- A two-step numerical comparison applied to the actual partial sums. -/
theorem clifford_rank_product_two_step (m s : Nat) (hm : 1 ≤ m) (hs : s ≤ 2 * m) :
    9 * (cliffordRowRank (2 * m) s * cliffordColRank (2 * m) s) < 16 * 128 ^ m :=
  clifford_rank_product_scaled_lt 2 m s 128 hs (pow_sq_256_lt_pow_sq_27_mul_128 m hm)

/-- A three-step numerical comparison applied to the actual partial sums. -/
theorem clifford_rank_product_three_step (m s : Nat) (hm : 1 ≤ m) (hs : s ≤ 3 * m) :
    9 * (cliffordRowRank (3 * m) s * cliffordColRank (3 * m) s) < 16 * 924 ^ m :=
  clifford_rank_product_scaled_lt 3 m s 924 hs
    (Nat.pow_lt_pow_left sq_662_and_cube_256_bounds.2.1 (Nat.ne_of_gt hm))

private theorem scaled_256_pow_lt_scaled_12_pow (m : Nat) (hm : 3 ≤ m) :
    16 * 256 ^ m < 9 * 27 ^ m * 12 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [mul_assoc, ← mul_pow, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide)
    (Nat.pow_le_pow_left nat_256_lt_27_mul_12.le k) (Nat.pow_pos (by decide))

/-- The product of the two finite sums is strictly less than `12^m` for positive `m`. -/
theorem clifford_rank_product_lt_12_pow (m s : Nat) (hm : 1 ≤ m) (hs : s ≤ m) :
    cliffordRowRank m s * cliffordColRank m s < 12 ^ m := by
  by_cases hm3 : 3 ≤ m
  · exact Nat.lt_of_mul_lt_mul_left
      ((clifford_universal_entropy_product_bound m s hs).trans_lt
        (scaled_256_pow_lt_scaled_12_pow m hm3))
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> decide
  · rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> decide

/-- The four-step change `(n, k) ↦ (n + 4, k + 1)`, with denominators cleared. -/
theorem choose_step4_identity (n k : Nat) (hk : k ≤ n) :
    Nat.choose (n + 4) (k + 1) * ((k + 1) * (n - k + 3) * (n - k + 2) * (n - k + 1)) =
      Nat.choose n k * ((n + 4) * (n + 3) * (n + 2) * (n + 1)) := by
  rw [← Nat.sub_add_comm hk, ← Nat.sub_add_comm hk, ← Nat.sub_add_comm hk,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Nat.add_one_mul_choose_eq (n + 3) k,
    mul_assoc (n + 4), ← Nat.choose_mul_succ_eq (n + 2) k]
  calc
    _ = Nat.choose (n + 2) k * (n + 2 - k) * (n + 1 - k) * ((n + 4) * (n + 3)) := by
      ring
    _ = Nat.choose (n + 1) k * (n + 1 - k) * (n + 2) * ((n + 4) * (n + 3)) := by
      rw [← Nat.choose_mul_succ_eq (n + 1) k, mul_right_comm _ (n + 2)]
    _ = _ := by rw [← Nat.choose_mul_succ_eq n k]; ac_rfl

/-- Increasing `m` by two increases the upper index by four and the lower index by one. -/
theorem clifford_binom_step2_mul_27_le_mul_256 (m : Nat) :
    27 * Nat.choose (2 * (m + 2) + 1) ((m + 2) / 2) ≤
      256 * Nat.choose (2 * m + 1) (m / 2) := by
  let n := 2 * m + 1
  let k := m / 2
  let D := (k + 1) * (n - k + 3) * (n - k + 2) * (n - k + 1)
  have hD : 0 < D := by unfold D; positivity
  have hpoly : 27 * ((n + 4) * (n + 3) * (n + 2) * (n + 1)) ≤ 256 * D := by
    unfold D
    by_cases h : m % 2 = 0
    · rw [show n - k = 3 * k + 1 by omega, show n = 4 * k + 1 by omega]
      ring_nf
      omega
    · rw [show n - k = 3 * k + 3 by omega, show n = 4 * k + 3 by omega]
      ring_nf
      omega
  rw [show 2 * (m + 2) + 1 = n + 4 by omega, show (m + 2) / 2 = k + 1 by omega]
  apply Nat.le_of_mul_le_mul_right _ hD
  rw [mul_assoc, choose_step4_identity n k (by omega), mul_left_comm 27,
    mul_assoc 256, mul_left_comm 256]
  exact Nat.mul_le_mul_left _ hpoly

/-- A strict bound for the square of the coefficient at index `⌊m/2⌋` in row `2m + 1`. -/
theorem clifford_central_binom_strict_entropy_bound (m : Nat) (hm : 1 ≤ m) :
    Nat.choose (2 * m + 1) (m / 2) ^ 2 * 27 ^ m < 256 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  clear hm
  induction r using Nat.twoStepInduction with
  | zero | one => decide
  | more k ih _ =>
    let n := k + 1
    calc
      _ = (27 * Nat.choose (2 * (n + 2) + 1) ((n + 2) / 2)) ^ 2 * 27 ^ n := by
        change Nat.choose (2 * (n + 2) + 1) ((n + 2) / 2) ^ 2 * 27 ^ (n + 2) = _
        rw [pow_add 27 n 2, mul_pow, mul_comm (27 ^ n), ← mul_assoc, mul_comm _ (27 ^ 2)]
      _ ≤ (256 * Nat.choose (2 * n + 1) (n / 2)) ^ 2 * 27 ^ n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (clifford_binom_step2_mul_27_le_mul_256 n) 2)
      _ < 256 ^ (n + 2) := by
        rw [mul_pow, mul_assoc, pow_add 256 n 2, mul_comm (256 ^ n)]
        exact Nat.mul_lt_mul_of_pos_left ih (by decide)

/-! ### 3. A column-cut minor and Kronecker products over commutative rings -/

section Matrices

variable {R : Type*} [CommRing R]

/-- With rows `(x,u)` and columns `(y,v)`, subtract `A x y · δ(u,0) · δ(v,0)` from `SWAP`. -/
def n2SubColCut (a00 a01 a10 a11 : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of (fun i j : Fin 4 =>
    (swapTensor (i.val / 2) (j.val / 2) (i.val % 2) (j.val % 2) : R)) -
    kron2 !![a00, a01; a10, a11] !![1, 0; 0, 0]

/-- Select rows and columns `01, 10, 11` of the column cut. -/
def n2Minor (a00 a01 a10 a11 : R) : Matrix (Fin 3) (Fin 3) R :=
  (n2SubColCut a00 a01 a10 a11).submatrix Fin.succ Fin.succ

theorem n2Minor_eq (a00 a01 a10 a11 : R) :
    n2Minor a00 a01 a10 a11 = !![0, 1, 0; 1, -a11, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n2Minor, n2SubColCut, kron2, swapTensor, Matrix.reindex_apply,
      Matrix.kroneckerMap_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- The inverse depends only on the surviving entry of `A`. -/
def n2MinorInv (a11 : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a11, 1, 0; 1, 0, 0; 0, 0, 1]

theorem n2Minor_det (a00 a01 a10 a11 : R) : (n2Minor a00 a01 a10 a11).det = -1 := by
  simp [n2Minor_eq, Matrix.det_fin_three]

theorem n2_det_minus_one_minor_obstruction [Nontrivial R] (a00 a01 a10 a11 : R) :
    (n2Minor a00 a01 a10 a11).det = -1 ∧ (n2Minor a00 a01 a10 a11).det ≠ 0 := by
  simp [n2Minor_det]

theorem n2_minor_exact_inverse (a00 a01 a10 a11 : R) :
    n2Minor a00 a01 a10 a11 * n2MinorInv a11 = 1 ∧
    n2MinorInv a11 * n2Minor a00 a01 a10 a11 = 1 := by
  rw [n2Minor_eq]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [n2MinorInv, Matrix.mul_apply, Fin.sum_univ_three]

/-- A `3 × 3` matrix factoring through two coordinates has zero determinant. -/
theorem det3_rank2_product_eq_zero (U : Matrix (Fin 3) (Fin 2) R)
    (V : Matrix (Fin 2) (Fin 3) R) : (U * V).det = 0 := by
  simp only [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem n2_minor_no_rank2_factorization [Nontrivial R] (a00 a01 a10 a11 : R)
    (U : Matrix (Fin 3) (Fin 2) R) (V : Matrix (Fin 2) (Fin 3) R) :
    n2Minor a00 a01 a10 a11 ≠ U * V := by
  intro h
  apply (n2_det_minus_one_minor_obstruction a00 a01 a10 a11).2
  rw [h, det3_rank2_product_eq_zero]

/-- A factorization of the full cut would restrict to one of its invertible submatrices. -/
theorem n2_subColCut_no_rank2_factorization [Nontrivial R] (a00 a01 a10 a11 : R)
    (U : Matrix (Fin 4) (Fin 2) R) (V : Matrix (Fin 2) (Fin 4) R) :
    n2SubColCut a00 a01 a10 a11 ≠ U * V := by
  intro h
  apply n2_minor_no_rank2_factorization a00 a01 a10 a11
    (U.submatrix Fin.succ id) (V.submatrix id Fin.succ)
  rw [n2Minor, h, Matrix.submatrix_mul U V Fin.succ id Fin.succ Function.bijective_id]

/-- Delete row `r` and column `c` from a `4 × 4` matrix. -/
def minor3of4 (M : Matrix (Fin 4) (Fin 4) R) (r c : Fin 4) : Matrix (Fin 3) (Fin 3) R :=
  M.submatrix r.succAbove c.succAbove

private theorem det3_zero_of_det_left (F G : Matrix (Fin 2) (Fin 2) R) (hF : F.det = 0)
    (r₁ c₁ r₂ c₂ : Fin 3 → Fin 2) :
    (Matrix.of fun i j => F (r₁ i) (c₁ j) * G (r₂ i) (c₂ j)).det = 0 := by
  have hcross (i j k l : Fin 2) : F i k * F j l = F i l * F j k := by
    rw [Matrix.det_fin_two, sub_eq_zero] at hF
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [mul_comm, hF]
  -- Two of the three rows use the same row of G. Expand along the remaining row.
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, r₂ (r.succAbove 0) = r₂ (r.succAbove 1) := by
    by_cases h : r₂ 0 = r₂ 1
    · exact ⟨2, h⟩
    by_cases h' : r₂ 0 = r₂ 2
    · exact ⟨1, h'⟩
    exact ⟨0, show r₂ 1 = r₂ 2 by omega⟩
  rw [Matrix.det_succ_row _ r]
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
  rw [Matrix.det_fin_two, sub_eq_zero]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, hr]
  rw [mul_mul_mul_comm, hcross, mul_comm (G _ _) (G _ _), ← mul_mul_mul_comm]

/-- Every choice of three rows and columns gives zero determinant if either factor
has zero determinant. No cancellation or division in `R` is needed. -/
theorem n2_kronecker_submatrix_det_eq_zero (F G : Matrix (Fin 2) (Fin 2) R)
    (h : F.det = 0 ∨ G.det = 0) (r c : Fin 3 → Fin 4) :
    ((kron2 F G).submatrix r c).det = 0 := by
  let rows : Fin 3 → Fin 2 × Fin 2 := finProdFinEquiv.symm ∘ r
  let cols : Fin 3 → Fin 2 × Fin 2 := finProdFinEquiv.symm ∘ c
  change (Matrix.of fun i j : Fin 3 =>
    F (rows i).1 (cols j).1 * G (rows i).2 (cols j).2).det = 0
  rcases h with hF | hG
  · exact det3_zero_of_det_left F G hF (Prod.fst ∘ rows) (Prod.fst ∘ cols)
      (Prod.snd ∘ rows) (Prod.snd ∘ cols)
  · simp_rw [mul_comm (F _ _)]
    exact det3_zero_of_det_left G F hG (Prod.snd ∘ rows) (Prod.snd ∘ cols)
      (Prod.fst ∘ rows) (Prod.fst ∘ cols)

/-- In particular, every minor obtained by deleting one row and one column vanishes. -/
theorem n2_rank1_col_excludes_row_rank_3 (F G : Matrix (Fin 2) (Fin 2) R)
    (h : F.det = 0 ∨ G.det = 0) (rSkip cSkip : Fin 4) :
    (minor3of4 (kron2 F G) rSkip cSkip).det = 0 :=
  n2_kronecker_submatrix_det_eq_zero F G h rSkip.succAbove cSkip.succAbove

end Matrices

/-! ### 4. Roots of unity -/

/-- The quadratic algebra with generator `ω` satisfying `ω² = -1 - ω`. -/
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

/-- The cubic root `ω` in the basis `(1, ω)` of the Eisenstein integers. -/
def zeta3 : Eisenstein := ⟨0, 1⟩

/-- The Gaussian integer `i`, whose square is `-1`. -/
def zeta4 : GaussianInt := Zsqrtd.sqrtd

theorem eisenstein_zeta3_sq_ne_one : zeta3 ^ 3 = 1 ∧ zeta3 ^ 2 ≠ 1 := by
  decide

theorem gaussian_zeta4_sq_ne_one :
    zeta4 ^ 4 = 1 ∧ zeta4 ^ 2 = -1 ∧ zeta4 ^ 2 ≠ 1 := by
  decide

end Papers.real_clifford_fierz_crossing.CliffordEntropyRate
