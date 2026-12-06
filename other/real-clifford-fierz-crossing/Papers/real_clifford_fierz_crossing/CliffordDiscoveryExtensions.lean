/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.real_clifford_fierz_crossing.CliffordEntropyRate
public import Papers.real_clifford_fierz_crossing.CliffordFierzIdentity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions

These identities concern finite sums of binomial coefficients and integer powers of `-1`.
In the asymmetric `(2, 2m - 1)` comparison, the products are of the row and column
binomial bounds from `CliffordEntropyRate`, not matrix ranks computed from tensors.

* For `s ≤ m` and `L ≤ m - s`, reversing the index of `α` gives `β` up to the sign
  `(-1)^((m - L)(m - L + 1)/2)`. The same sign is the sum of the beta row for `L ≤ m`.
* The grade-`k` blade-square sum for `Cl_{m+1,m}(ℝ)` equals `Nat.choose m (k / 2)`.
  Its sum over grades `0` through `m` is `2^m`, and over all grades it is `2^(m + 1)`.
* Two applications of Pascal's identity yield
  `4 * maxSymRankProd (m - 1) < maxSymRankProd m` for every `m ≥ 2`.
* Reflection, reciprocity and weighted orthogonality of the Krawtchouk entries imply
  `∑_{K=0}^n K_n(L, K) K_n(K, J) = 2^n δ_{L,J}` for every `L` and `J ≤ n`.
  The reflection and step recurrences also give the blade-square convolutions.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions

open Papers.real_clifford_fierz_crossing.CliffordFierzIdentity
open Papers.real_clifford_fierz_crossing.CliffordEntropyRate

/-! ### 1. Signed alpha-beta duality and beta reconstruction -/

/-- Addition of triangular numbers, including the cross term `s * j`. -/
theorem triangular_add (s j : Nat) :
    s * (s + 1) / 2 + s * j + j * (j + 1) / 2 = (s + j) * (s + j + 1) / 2 := by
  apply Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one s),
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one j),
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (s + j))]
  ring

/-- Reversing `s` in `α` gives `β` up to the triangular sign depending only on `m - L`. -/
theorem cliffordBeta_eq_neg_one_pow_mul_cliffordAlpha (m s L : Nat)
    (hs : s ≤ m) (hL : L ≤ m - s) :
    cliffordBeta m s L =
      (-1 : Int) ^ ((m - L) * (m - L + 1) / 2) * cliffordAlpha m (m - s) L := by
  let j := m - s - L
  have htri := triangular_add s j
  rw [show s + j = m - L by omega] at htri
  have hsign :
      (-1 : Int) ^ (s * (s + 1) / 2 + s * j) =
        (-1 : Int) ^ ((m - L) * (m - L + 1) / 2) * (-1 : Int) ^ (j * (j + 1) / 2) := by
    rw [← htri, pow_add _ _ (j * (j + 1) / 2), mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, mul_one]
  unfold cliffordBeta cliffordAlpha
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [Nat.sub_sub_self hs, hsign]
  simp only [j, mul_assoc]

/-- Reversing `s` preserves the magnitude of the coefficient, including outside its support. -/
theorem cliffordBeta_natAbs_eq_cliffordAlpha_natAbs (m s L : Nat) (hs : s ≤ m) :
    (cliffordBeta m s L).natAbs = (cliffordAlpha m (m - s) L).natAbs := by
  by_cases hL : L ≤ m - s
  · rw [cliffordBeta_eq_neg_one_pow_mul_cliffordAlpha m s L hs hL]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  · simp [cliffordBeta, cliffordAlpha, Nat.lt_of_not_ge hL]

/-- The beta row sums to the triangular sign on its support `0 ≤ s ≤ m - L`. -/
theorem sum_beta_eq_neg_one_pow (m L : Nat) (hL : L ≤ m) :
    (∑ s ∈ Finset.range (m - L + 1), cliffordBeta m s L) =
      (-1 : Int) ^ ((m - L) * (m - L + 1) / 2) := by
  calc
    _ = (-1 : Int) ^ ((m - L) * (m - L + 1) / 2) *
        ∑ j ∈ Finset.range (m - L + 1), cliffordAlpha m (L + j) L := by
      rw [← Finset.sum_range_reflect (fun j => cliffordAlpha m (L + j) L), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.mp hs
      rw [show L + (m - L + 1 - 1 - s) = m - s by omega]
      exact cliffordBeta_eq_neg_one_pow_mul_cliffordAlpha m s L (by omega) (by omega)
    _ = _ := by rw [sum_alpha_eq_one m L hL, mul_one]

/-- Extending the beta row to `0 ≤ s ≤ m` adds only zeros. -/
theorem sum_beta_full_eq_neg_one_pow (m L : Nat) (hL : L ≤ m) :
    (∑ s ∈ Finset.range (m + 1), cliffordBeta m s L) =
      (-1 : Int) ^ ((m - L) * (m - L + 1) / 2) := by
  rw [← sum_beta_eq_neg_one_pow m L hL]
  refine Finset.eventually_constant_sum (fun s hs => ?_) (by omega)
  unfold cliffordBeta
  exact ite_eq_left (by omega)

/-- The beta sum at `m = 1, L = 0` is a counterexample to a constant row sum of `+1`. -/
theorem sum_beta_ne_one_at_m1_L0 :
    (∑ s ∈ Finset.range 2, cliffordBeta 1 s 0) = -1 ∧
      (∑ s ∈ Finset.range 2, cliffordBeta 1 s 0) ≠ 1 := by
  decide

/-! ### Krawtchouk recurrences shared by the signature and orthogonality proofs -/

/-- Integer Krawtchouk entry, with the dimension first and row and column indices last.
    This is the same polynomial as in the Fierz matrix. -/
def krawtchoukInt (n L K : Nat) : Int :=
  krawtchouk L K n

private theorem krawtchoukInt_eq_sum (n L K : Nat) :
    krawtchoukInt n L K = ∑ j ∈ Finset.range (L + 1),
      (-1 : Int) ^ j * ↑(Nat.choose K j * Nat.choose (n - K) (L - j)) := by
  simp only [krawtchoukInt, krawtchouk, Nat.cast_mul, mul_assoc]

/-- The constant coefficient is `1`. -/
theorem krawtchoukInt_zero_L (n K : Nat) : krawtchoukInt n 0 K = 1 := by
  simp [krawtchoukInt_eq_sum]

private theorem krawtchoukInt_eq_zero_of_lt (n L K : Nat) (hL : n < L) (hK : K ≤ n) :
    krawtchoukInt n L K = 0 := by
  rw [krawtchoukInt_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : K < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  · simp [Nat.choose_eq_zero_of_lt (show n - K < L - j by omega)]

/-- Krawtchouk reflection: `K_n(L, n - K) = (-1)^L K_n(L, K)` for `K ≤ n`. -/
theorem krawtchoukInt_refl (n L K : Nat) (hK : K ≤ n) :
    krawtchoukInt n L (n - K) = (-1 : Int) ^ L * krawtchoukInt n L K := by
  rw [krawtchoukInt_eq_sum, krawtchoukInt_eq_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (L + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsign : (-1 : Int) ^ (L - j) = (-1 : Int) ^ L * (-1 : Int) ^ j := by
    rw [← pow_add, show L + j = L - j + 2 * j by omega, pow_add,
      (even_two_mul j).neg_one_pow, mul_one]
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hj', Nat.sub_sub_self hK,
    Nat.mul_comm (Nat.choose K j), hsign, mul_assoc]

/-- Increasing the dimension at fixed `K` multiplies the generating function by `1 + x`. -/
theorem krawtchoukInt_succ_left (n L K : Nat) (hK : K ≤ n) :
    krawtchoukInt (n + 1) (L + 1) K = krawtchoukInt n (L + 1) K + krawtchoukInt n L K := by
  simp only [krawtchoukInt_eq_sum]
  rw [Finset.sum_range_succ _ (L + 1), Finset.sum_range_succ _ (L + 1), add_right_comm,
    ← Finset.sum_add_distrib]
  simp only [Nat.sub_self, Nat.choose_zero_right]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.succ_sub hK, Nat.succ_sub hj', Nat.choose_succ_succ, Nat.mul_add, Nat.cast_add,
    mul_add, add_comm]

/-- Increasing both the dimension and `K` multiplies the generating function by `1 - x`. -/
theorem krawtchoukInt_succ_right (n L K : Nat) (hK : K ≤ n) :
    krawtchoukInt (n + 1) (L + 1) (K + 1) = krawtchoukInt n (L + 1) K - krawtchoukInt n L K := by
  apply mul_left_cancel₀ (show (-1 : Int) ^ (L + 1) ≠ 0 by simp)
  rw [← krawtchoukInt_refl _ _ _ (Nat.succ_le_succ hK), Nat.succ_sub_succ_eq_sub,
    krawtchoukInt_succ_left _ _ _ (Nat.sub_le n K), krawtchoukInt_refl _ _ _ hK,
    krawtchoukInt_refl _ _ _ hK, pow_succ]
  ring

/-! ### 2. Split Clifford blade-square signature and Frobenius-Schur excess -/

/-- The `x^k` coefficient of `(1 - x²)^m`, namely `∑_b (-1)^b C(m,b) C(m,k-b)`. -/
def altVandermondeSym (m k : Nat) : Int :=
  krawtchoukInt (m + m) k m

/-- The `x^k` coefficient of `(1 - x)^m (1 + x)^(m+1)`. -/
def altVandermondeSplit (m k : Nat) : Int :=
  krawtchoukInt (m + m + 1) k m

/-- Signed count of grade-`k` blades in `Cl_{m+1,m}(ℝ)`. A blade with `b` negative-square
    generators contributes the sign `(-1)^(k(k-1)/2 + b)`. -/
def cliffordGradeSqSum (m k : Nat) : Int :=
  ∑ b ∈ Finset.range (k + 1), (-1 : Int) ^ (k * (k - 1) / 2 + b) *
    ↑(Nat.choose m b * Nat.choose (m + 1) (k - b))

/-- Reflection about the central column forces every odd coefficient to vanish. -/
theorem altVandermondeSym_odd (m j : Nat) : altVandermondeSym m (2 * j + 1) = 0 := by
  have h := krawtchoukInt_refl (m + m) (2 * j + 1) m (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel, (odd_two_mul_add_one j).neg_one_pow, neg_one_mul] at h
  unfold altVandermondeSym
  omega

/-- Multiplication by `1 + x` relates the split and symmetric coefficients. -/
theorem altVandermondeSplit_succ (m k : Nat) :
    altVandermondeSplit m (k + 1) = altVandermondeSym m (k + 1) + altVandermondeSym m k :=
  krawtchoukInt_succ_left (m + m) k m (Nat.le_add_right _ _)

/-- Two Pascal steps multiply the symmetric generating function by `1 - x²`. -/
theorem altVandermondeSym_step (m k : Nat) :
    altVandermondeSym (m + 1) (k + 2) =
      altVandermondeSym m (k + 2) - altVandermondeSym m k := by
  unfold altVandermondeSym
  rw [show m + 1 + (m + 1) = m + m + 1 + 1 by omega,
    krawtchoukInt_succ_right (m + m + 1) (k + 1) m (by omega),
    krawtchoukInt_succ_left (m + m) (k + 1) m (by omega),
    krawtchoukInt_succ_left (m + m) k m (by omega)]
  ring

/-- The coefficient of `x^(2j)` in `(1 - x²)^m` is `(-1)^j C(m,j)`. -/
theorem altVandermondeSym_even (m j : Nat) :
    altVandermondeSym m (2 * j) = (-1 : Int) ^ j * (Nat.choose m j : Int) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp [altVandermondeSym, krawtchoukInt_zero_L]
    | succ j =>
      have hz := krawtchoukInt_eq_zero_of_lt 0 (2 * (j + 1)) 0 (by omega) le_rfl
      simp [altVandermondeSym, hz]
  | succ m ih =>
    cases j with
    | zero => simp [altVandermondeSym, krawtchoukInt_zero_L]
    | succ j =>
      rw [Nat.mul_succ, altVandermondeSym_step, ← Nat.mul_succ, ih, ih,
        Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- Both grades `2j` and `2j + 1` have split coefficient `(-1)^j C(m,j)`. -/
theorem altVandermondeSplit_eq (m k : Nat) :
    altVandermondeSplit m k = (-1 : Int) ^ (k / 2) * (Nat.choose m (k / 2) : Int) := by
  cases k with
  | zero => simp [altVandermondeSplit, krawtchoukInt_zero_L]
  | succ k =>
    rw [altVandermondeSplit_succ]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [altVandermondeSym_odd, altVandermondeSym_even, zero_add,
        show (2 * j + 1) / 2 = j by omega]
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, altVandermondeSym_even,
        altVandermondeSym_odd, add_zero, Nat.mul_div_cancel_left _ Nat.zero_lt_two]

/-- The blade reordering sign `(-1)^(k(k-1)/2)` is `(-1)^⌊k/2⌋`. -/
theorem neg_one_pow_blade_tri_eq_half (k : Nat) :
    (-1 : Int) ^ (k * (k - 1) / 2) = (-1 : Int) ^ (k / 2) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1)]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [neg_one_pow_tri_even, show (2 * j + 1) / 2 = j by omega]
    · rw [neg_one_pow_tri_odd, show (2 * j + 1 + 1) / 2 = j + 1 by omega, pow_succ,
        mul_neg_one]

/-- The blade reordering sign cancels the split coefficient's sign at every grade. -/
theorem cliffordGradeSqSum_eq_choose (m k : Nat) :
    cliffordGradeSqSum m k = (Nat.choose m (k / 2) : Int) := by
  calc
    _ = (-1 : Int) ^ (k * (k - 1) / 2) * altVandermondeSplit m k := by
      unfold cliffordGradeSqSum altVandermondeSplit
      rw [krawtchoukInt_eq_sum, Finset.mul_sum, show m + m + 1 - m = m + 1 by omega]
      simp only [pow_add, mul_assoc]
    _ = _ := by
      rw [altVandermondeSplit_eq, neg_one_pow_blade_tri_eq_half, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul]

/-- Every grade through `2m + 1` has strictly positive blade-square signature. -/
theorem cliffordGradeSqSum_pos (m k : Nat) (hk : k ≤ 2 * m + 1) :
    0 < cliffordGradeSqSum m k := by
  rw [cliffordGradeSqSum_eq_choose, Nat.cast_pos]
  exact Nat.choose_pos (by omega)

/-- Summing all grades of `Cl_{m+1,m}(ℝ)` counts each binomial coefficient twice. -/
theorem clifford_full_algebra_signature_sum (m : Nat) :
    (∑ k ∈ Finset.range (2 * m + 2), cliffordGradeSqSum m k) = ((2 ^ (m + 1) : Nat) : Int) := by
  have hpairs :
      (∑ j ∈ Finset.range (m + 1), 2 * (Nat.choose m j : Int)) =
        ∑ k ∈ Finset.range (2 * (m + 1)), cliffordGradeSqSum m k := by
    refine Finset.sum_range_induction _
      (fun d => ∑ k ∈ Finset.range (2 * d), cliffordGradeSqSum m k) (by simp) _ ?_
    intro j _
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, cliffordGradeSqSum_eq_choose,
      cliffordGradeSqSum_eq_choose, Nat.mul_div_cancel_left _ Nat.zero_lt_two,
      show (2 * j + 1) / 2 = j by omega]
    ring
  rw [← Nat.mul_succ, ← hpairs, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

/-- The low grades `0 ≤ k ≤ m` contribute half the total signature, giving the
    Frobenius-Schur excess `2^m`. -/
theorem clifford_half_grade_frobenius_schur_excess (m : Nat) :
    (∑ k ∈ Finset.range (m + 1), cliffordGradeSqSum m k) = ((2 ^ m : Nat) : Int) := by
  have htail :
      (∑ k ∈ Finset.range (m + 1), cliffordGradeSqSum m (m + 1 + k)) =
        ∑ k ∈ Finset.range (m + 1), cliffordGradeSqSum m k := by
    rw [← Finset.sum_range_reflect (cliffordGradeSqSum m)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [cliffordGradeSqSum_eq_choose, cliffordGradeSqSum_eq_choose]
    exact congrArg Nat.cast (Nat.choose_symm_of_eq_add (by omega))
  have h := clifford_full_algebra_signature_sum m
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add, htail,
    Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

/-! ### 3. Asymmetric `(2, 2m - 1)` factorization and finite-`m` strict dominance -/

/-- One Pascal step for a binomial partial sum, including the boundary coefficient. -/
theorem sumBinom_step1_identity (n t : Nat) :
    sumBinom (n + 1) (t + 1) = 2 * sumBinom n t + Nat.choose n (t + 1) := by
  unfold sumBinom
  have h := Finset.sum_range_succ' (Nat.choose n) (t + 1)
  rw [Finset.sum_range_succ _ (t + 1)] at h
  rw [Finset.sum_range_succ' _ (t + 1)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right] at h ⊢
  omega

/-- Two Pascal steps express the deviation from quadrupling as a binomial difference. -/
theorem sumBinom_step2_identity (n t : Nat) :
    sumBinom (n + 2) (t + 1) + Nat.choose n t =
      4 * sumBinom n t + Nat.choose n (t + 1) := by
  rw [sumBinom_step1_identity (n + 1) t, Nat.choose_succ_succ']
  cases t with
  | zero => simp [sumBinom]; omega
  | succ k =>
    rw [sumBinom_step1_identity n k]
    have h : sumBinom n (k + 1) = sumBinom n k + Nat.choose n (k + 1) :=
      Finset.sum_range_succ _ _
    rw [h]
    omega

/-- Strict ascent of adjacent binomial coefficients before the middle of a row. -/
theorem choose_lt_succ_of_two_mul_lt (n t : Nat) (h : 2 * t + 1 < n) :
    Nat.choose n t < Nat.choose n (t + 1) := by
  have hlt := Nat.mul_lt_mul_of_pos_left (show t + 1 < n - t by omega)
    (Nat.choose_pos (show t ≤ n by omega))
  rw [← Nat.choose_succ_right_eq] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Before the middle, two Pascal steps more than quadruple the partial sum. -/
theorem sumBinom_step2_gt_four_mul (n t : Nat) (h : 2 * t + 1 < n) :
    4 * sumBinom n t < sumBinom (n + 2) (t + 1) := by
  have hid := sumBinom_step2_identity n t
  have hlt := choose_lt_succ_of_two_mul_lt n t h
  omega

/-- Monotonicity of a binomial partial sum under a two-row shift. -/
theorem sumBinom_le_step2 (n t : Nat) : sumBinom n t ≤ sumBinom (n + 2) t :=
  Finset.sum_le_sum fun k _ => Nat.choose_le_add n 2 k

/-- Product of the row and column bounds for the asymmetric `(2, 2m - 1)` split. -/
def asym2PieceProd (m s1 s2 : Nat) : Nat :=
  (cliffordRowRank 1 s1 * cliffordRowRank (m - 1) s2) *
    (cliffordColRank 1 s1 * cliffordColRank (m - 1) s2)

/-- The first factor multiplies the product of bounds by four for either admissible `s1`. -/
theorem asym2_piece_rank_prod_eq_four_mul (m s1 s2 : Nat) (hs1 : s1 ≤ 1) :
    asym2PieceProd m s1 s2 =
      4 * (cliffordRowRank (m - 1) s2 * cliffordColRank (m - 1) s2) := by
  have h1 : cliffordRowRank 1 s1 * cliffordColRank 1 s1 = 4 := by
    rcases (show s1 = 0 ∨ s1 = 1 by omega) with rfl | rfl <;> decide
  unfold asym2PieceProd
  rw [mul_mul_mul_comm, h1]

/-- Maximum product of the symmetric row and column bounds over `0 ≤ s ≤ k`. -/
def maxSymRankProdUpTo (m k : Nat) : Nat :=
  (Finset.range (k + 1)).sup fun s => cliffordRowRank m s * cliffordColRank m s

/-- Maximum product of the symmetric row and column bounds over `0 ≤ s ≤ m`. -/
def maxSymRankProd (m : Nat) : Nat :=
  maxSymRankProdUpTo m m

/-- For `m ≥ 2` and `s ≤ m - 1`, some symmetric product of bounds strictly exceeds
    the asymmetric one. The proof uses `s + 1` below the last index and `s` at that index. -/
theorem asym2_strictly_beats_sym_pointwise (m s : Nat) (hm : 2 ≤ m) (hs : s ≤ m - 1) :
    ∃ s' : Nat, s' ≤ m ∧
      4 * (cliffordRowRank (m - 1) s * cliffordColRank (m - 1) s) <
        cliffordRowRank m s' * cliffordColRank m s' := by
  have hm2 : 2 * m + 1 = (2 * (m - 1) + 1) + 2 := by omega
  have hpos (n t : Nat) : 0 < sumBinom n t := by
    unfold sumBinom
    rw [Finset.sum_range_succ', Nat.choose_zero_right]
    exact Nat.succ_pos _
  by_cases hhalf : 2 * s + 1 < 2 * (m - 1) + 1
  · refine ⟨s + 1, by omega, ?_⟩
    have hc : 4 * cliffordColRank (m - 1) s < cliffordColRank m (s + 1) := by
      unfold cliffordColRank
      rw [hm2]
      exact sumBinom_step2_gt_four_mul _ _ hhalf
    have hr : cliffordRowRank (m - 1) s ≤ cliffordRowRank m (s + 1) := by
      unfold cliffordRowRank
      rw [hm2, show m - (s + 1) = m - 1 - s by omega]
      exact sumBinom_le_step2 _ _
    rw [mul_left_comm]
    exact (Nat.mul_lt_mul_of_pos_left hc (hpos _ _)).trans_le (Nat.mul_le_mul_right _ hr)
  · refine ⟨s, by omega, ?_⟩
    have hr : 4 * cliffordRowRank (m - 1) s < cliffordRowRank m s := by
      unfold cliffordRowRank
      rw [hm2, show m - s = (m - 1 - s) + 1 by omega]
      exact sumBinom_step2_gt_four_mul _ _ (by omega)
    have hc : cliffordColRank (m - 1) s ≤ cliffordColRank m s := by
      unfold cliffordColRank
      rw [hm2]
      exact sumBinom_le_step2 _ _
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right hr (hpos _ _)).trans_le (Nat.mul_le_mul_left _ hc)

/-- The asymmetric split has a strictly smaller maximum product of bounds for `m ≥ 2`. -/
theorem four_mul_maxSymRankProd_lt (m : Nat) (hm : 2 ≤ m) :
    4 * maxSymRankProd (m - 1) < maxSymRankProd m := by
  unfold maxSymRankProd maxSymRankProdUpTo
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (m - 1 + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun s => cliffordRowRank (m - 1) s * cliffordColRank (m - 1) s)
  rw [heq]
  obtain ⟨s', hs', hlt⟩ := asym2_strictly_beats_sym_pointwise m s hm
    (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
  exact hlt.trans_le (Finset.le_sup (f := fun i => cliffordRowRank m i * cliffordColRank m i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hs')))

/-! ### 4. Krawtchouk reciprocity, weighted orthogonality and involution -/

/-- The two ways to count subsets of sizes `K` and `L` with intersection of size `j`. -/
theorem choose_krawtchouk_term_symm (n L K j : Nat)
    (hL : L ≤ n) (hK : K ≤ n) (hjL : j ≤ L) (hjK : j ≤ K) :
    Nat.choose n K * (Nat.choose K j * Nat.choose (n - K) (L - j)) =
      Nat.choose n L * (Nat.choose L j * Nat.choose (n - L) (K - j)) := by
  rw [← mul_assoc, ← mul_assoc, Nat.choose_mul hjK, Nat.choose_mul hjL, mul_assoc, mul_assoc]
  by_cases hsum : K + L - j ≤ n
  · rw [Nat.choose_symm_of_eq_add (show n - j = (K - j) + (n - K) by omega),
      Nat.choose_mul (show L - j ≤ n - K by omega), show n - j - (L - j) = n - L by omega,
      Nat.choose_symm_of_eq_add (show n - L = (n - K - (L - j)) + (K - j) by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show n - K < L - j by omega),
      Nat.choose_eq_zero_of_lt (show n - L < K - j by omega)]

private theorem krawtchoukInt_trunc (n L K : Nat) :
    krawtchoukInt n L K = ∑ j ∈ Finset.range (min L K + 1),
      (-1 : Int) ^ j * ↑(Nat.choose K j * Nat.choose (n - K) (L - j)) := by
  rw [krawtchoukInt_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hmin => ?_
  simp only [Finset.mem_range] at hj hmin
  simp [Nat.choose_eq_zero_of_lt (show K < j by omega)]

/-- Weighted reciprocity: `C(n,K) K_n(L,K) = C(n,L) K_n(K,L)`. -/
theorem krawtchoukInt_reciprocity (n L K : Nat) (hL : L ≤ n) (hK : K ≤ n) :
    (Nat.choose n K : Int) * krawtchoukInt n L K =
      (Nat.choose n L : Int) * krawtchoukInt n K L := by
  rw [krawtchoukInt_trunc n L K, krawtchoukInt_trunc n K L, min_comm K L,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_left_comm, mul_left_comm (Nat.choose n L : Int), ← Nat.cast_mul, ← Nat.cast_mul,
    choose_krawtchouk_term_symm n L K j hL hK (le_min_iff.mp hj').1 (le_min_iff.mp hj').2]

/-- Inner product of two Krawtchouk rows with binomial column weights. -/
def krawtchoukWeightedSum (n L J : Nat) : Int :=
  ∑ K ∈ Finset.range (n + 1),
    (Nat.choose n K : Int) * krawtchoukInt n L K * krawtchoukInt n J K

/-- Split Pascal's weights, then cancel the mixed terms from the two column recurrences.
    The lower-degree term is absent when either row is constant. -/
private theorem krawtchoukWeightedSum_succ (n L J : Nat) :
    krawtchoukWeightedSum (n + 1) L J =
      2 * krawtchoukWeightedSum n L J +
        (if L = 0 ∨ J = 0 then 0 else 2) * krawtchoukWeightedSum n (L - 1) (J - 1) := by
  have hsplit : krawtchoukWeightedSum (n + 1) L J =
      ∑ K ∈ Finset.range (n + 1), (Nat.choose n K : Int) *
        (krawtchoukInt (n + 1) L K * krawtchoukInt (n + 1) J K +
          krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) := by
    simpa only [krawtchoukWeightedSum, mul_assoc, mul_add, Finset.sum_add_distrib] using
      Finset.sum_choose_succ_mul
        (fun K _ => krawtchoukInt (n + 1) L K * krawtchoukInt (n + 1) J K) n
  rw [hsplit]
  unfold krawtchoukWeightedSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hK' := Nat.le_of_lt_succ (Finset.mem_range.mp hK)
  cases L <;> cases J <;>
    simp [krawtchoukInt_zero_L, krawtchoukInt_succ_left n _ K hK',
      krawtchoukInt_succ_right n _ K hK'] <;> ring

/-- Weighted orthogonality holds for all row indices, including the zero rows above `n`. -/
theorem krawtchoukWeightedSum_eq (n L J : Nat) :
    krawtchoukWeightedSum n L J =
      if L = J then ((2 ^ n * Nat.choose n L : Nat) : Int) else 0 := by
  induction n generalizing L J with
  | zero =>
    have hz (i : Nat) := krawtchoukInt_eq_zero_of_lt 0 (i + 1) 0 (Nat.succ_pos i) le_rfl
    cases L <;> cases J <;> simp [krawtchoukWeightedSum, krawtchoukInt_zero_L, hz]
  | succ n ih =>
    rw [krawtchoukWeightedSum_succ, ih, ih]
    cases L with
    | zero => cases J <;> simp [pow_succ, mul_comm]
    | succ L =>
      cases J with
      | zero => simp
      | succ J =>
        by_cases h : L = J
        · subst J
          simp [Nat.choose_succ_succ, pow_succ]
          ring
        · simp [h]

/-- Integer Krawtchouk involution: `∑_{K=0}^n K_n(L,K) K_n(K,J) = 2^n δ_{L,J}`.
    Only the column index `J` needs to be at most `n`. -/
theorem krawtchoukInt_involution (n L J : Nat) (hJ : J ≤ n) :
    (∑ K ∈ Finset.range (n + 1), krawtchoukInt n L K * krawtchoukInt n K J) =
      if L = J then ((2 ^ n : Nat) : Int) else 0 := by
  have hne : (Nat.choose n J : Int) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero_iff.mpr hJ)
  apply mul_left_cancel₀ hne
  calc
    _ = krawtchoukWeightedSum n L J := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hK' := Nat.le_of_lt_succ (Finset.mem_range.mp hK)
      rw [mul_left_comm, ← krawtchoukInt_reciprocity n J K hJ hK']
      ac_rfl
    _ = _ := by
      rw [krawtchoukWeightedSum_eq]
      by_cases h : L = J
      · subst J
        simp [mul_comm]
      · simp [h]

end Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions
