/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.real_clifford_fierz_crossing.CliffordGenerators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Papers.real_clifford_fierz_crossing.CliffordFierzIdentity

For every `K ≤ m`, the column coefficients `cliffordAlpha m s K` sum to one over `K ≤ s ≤ m`.
The proof separates even and odd distances `s - K` and telescopes the Chebyshev recurrence.
Both coefficient families satisfy the integer bound `2^m · |coefficient| ≤ 5^m`.

The remaining checks are finite: the Krawtchouk triangular transformation for `m = 1, …, 4`,
and the two tensor contractions and reconstruction of SWAP for `m = 1, 2`. The final numerical
comparison uses binomial sums, not ranks computed from the tensors.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordFierzIdentity

open Papers.real_clifford_fierz_crossing.CliffordGenerators
open Finset

/-! ### Coefficients and signs -/

theorem neg_one_pow_tri_even (r : Nat) :
    (-1 : Int) ^ (2 * r * (2 * r + 1) / 2) = (-1 : Int) ^ r := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_comm r,
    pow_mul, (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow]

theorem neg_one_pow_tri_odd (r : Nat) :
    (-1 : Int) ^ ((2 * r + 1) * (2 * r + 2) / 2) = -(-1 : Int) ^ r := by
  rw [show 2 * r + 2 = (r + 1) * 2 by omega, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0 < 2), pow_mul,
    (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow, pow_succ, mul_neg_one]

/-- Column-channel coefficient, extended by zero outside `K ≤ s ≤ m`. -/
def cliffordAlpha (m s K : Nat) : Int :=
  if K > s ∨ s > m then 0
  else
    let j := s - K
    let r := j / 2
    (-1 : Int) ^ (j * (j + 1) / 2) * ↑(2 ^ (m - s) : Nat) * ↑(Nat.choose (m - s + r) r)

/-- Row-channel coefficient, extended by zero outside `s ≤ m` and `L ≤ m - s`. -/
def cliffordBeta (m s L : Nat) : Int :=
  if s > m ∨ L > m - s then 0
  else
    let j := m - s - L
    let r := j / 2
    (-1 : Int) ^ (s * (s + 1) / 2 + s * j) * ↑(2 ^ s : Nat) * ↑(Nat.choose (s + r) r)

/-! ### Coefficient reconstruction -/

/-- The even-distance summand, supported on `2r ≤ d`. -/
def chebyshevTerm (d r : Nat) : Int :=
  if 2 * r ≤ d then
    (-1 : Int) ^ r * ↑(2 ^ (d - 2 * r) : Nat) * ↑(Nat.choose (d - r) r)
  else 0

/-- Chebyshev sum at one. -/
def chebyshevA (d : Nat) : Int := ∑ r ∈ range (d + 1), chebyshevTerm d r

theorem chebyshevTerm_zero (d : Nat) : chebyshevTerm d 0 = ((2 ^ d : Nat) : Int) := by
  simp [chebyshevTerm]

theorem chebyshevTerm_recurrence (d r : Nat) :
    chebyshevTerm (d + 2) (r + 1) =
      2 * chebyshevTerm (d + 1) (r + 1) - chebyshevTerm d r := by
  by_cases h : 2 * r ≤ d
  · have hsub : d + 2 - (r + 1) = d - r + 1 := by omega
    have hexp : d + 2 - 2 * (r + 1) = d - 2 * r := by omega
    have hmid : 2 * chebyshevTerm (d + 1) (r + 1) =
        (-1 : Int) ^ (r + 1) * ↑(2 ^ (d - 2 * r) : Nat) * ↑(Nat.choose (d - r) (r + 1)) := by
      by_cases hm : 2 * (r + 1) ≤ d + 1
      · have he : d - 2 * r = d + 1 - 2 * (r + 1) + 1 := by omega
        simp only [chebyshevTerm, hm, ↓reduceIte, Nat.add_sub_add_right, he,
          Nat.pow_succ, Int.natCast_mul]
        ring
      · simp [chebyshevTerm, hm, Nat.choose_eq_zero_of_lt (show d - r < r + 1 by omega)]
    rw [hmid]
    simp only [chebyshevTerm, h, show 2 * (r + 1) ≤ d + 2 by omega, ↓reduceIte, hsub,
      hexp, Nat.choose_succ_succ', Int.natCast_add, pow_succ]
    ring
  · simp [chebyshevTerm, h, show ¬ 2 * (r + 1) ≤ d + 2 by omega,
      show ¬ 2 * (r + 1) ≤ d + 1 by omega]

theorem chebyshevA_recurrence (d : Nat) :
    chebyshevA (d + 2) = 2 * chebyshevA (d + 1) - chebyshevA d := by
  have tail (n : Nat) : chebyshevTerm n (n + 1) = 0 := by
    simp [chebyshevTerm, show ¬ 2 * (n + 1) ≤ n by omega]
  unfold chebyshevA
  rw [sum_range_succ' (chebyshevTerm (d + 2)), sum_range_succ' (chebyshevTerm (d + 1)),
    sum_range_succ _ (d + 1), chebyshevTerm_recurrence, tail, tail]
  simp_rw [chebyshevTerm_recurrence]
  rw [sum_sub_distrib, ← mul_sum, chebyshevTerm_zero, chebyshevTerm_zero,
    Nat.pow_succ, Int.natCast_mul]
  ring

theorem chebyshevA_eq_succ (d : Nat) : chebyshevA d = (d : Int) + 1 := by
  have hp : ∀ n : Nat,
      chebyshevA n = (n : Int) + 1 ∧ chebyshevA (n + 1) = ↑(n + 1 : Nat) + 1 := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [chebyshevA_recurrence k, ih.2, ih.1]
      omega
  exact (hp d).1

/-- Column coefficient in terms of `d = m - K` and `j = s - K`. -/
def alphaShift (d j : Nat) : Int :=
  if j ≤ d then
    (-1 : Int) ^ (j * (j + 1) / 2) * ↑(2 ^ (d - j) : Nat) *
      ↑(Nat.choose (d - j + j / 2) (j / 2))
  else 0

private theorem alphaShift_even (d r : Nat) : alphaShift d (2 * r) = chebyshevTerm d r := by
  by_cases h : 2 * r ≤ d
  · simp only [alphaShift, chebyshevTerm, h, ↓reduceIte, show 2 * r / 2 = r by omega,
      show d - 2 * r + r = d - r by omega, neg_one_pow_tri_even]
  · simp [alphaShift, chebyshevTerm, h]

private theorem alphaShift_odd (d r : Nat) :
    alphaShift (d + 1) (2 * r + 1) = -chebyshevTerm d r := by
  by_cases h : 2 * r ≤ d
  · simp only [alphaShift, chebyshevTerm, h, show 2 * r + 1 ≤ d + 1 by omega, ↓reduceIte,
      show (2 * r + 1) / 2 = r by omega, Nat.add_sub_add_right,
      show d - 2 * r + r = d - r by omega, show 2 * r + 1 + 1 = 2 * r + 2 by omega,
      neg_one_pow_tri_odd, neg_mul]
  · simp [alphaShift, chebyshevTerm, h]

theorem sum_alphaShift_eq_one (d : Nat) :
    (∑ j ∈ range (d + 1), alphaShift d j) = 1 := by
  cases d with
  | zero => decide
  | succ k =>
    have hext : (∑ j ∈ range ((k + 2) * 2), alphaShift (k + 1) j) =
        ∑ j ∈ range (k + 2), alphaShift (k + 1) j :=
      eventually_constant_sum (fun j hj => by
        simp [alphaShift, show ¬ j ≤ k + 1 by omega]) (by omega)
    rw [← hext, sum_range_double]
    simp_rw [mul_comm _ 2, alphaShift_even, alphaShift_odd, ← sub_eq_add_neg]
    have htail : (∑ r ∈ range (k + 2), chebyshevTerm k r) = chebyshevA k := by
      rw [sum_range_succ, show chebyshevTerm k (k + 1) = 0 by
        simp [chebyshevTerm, show ¬ 2 * (k + 1) ≤ k by omega], add_zero]
      rfl
    rw [sum_sub_distrib, htail]
    change chebyshevA (k + 1) - chebyshevA k = 1
    rw [chebyshevA_eq_succ, chebyshevA_eq_succ]
    omega

/-- For fixed grade `K`, the column coefficients over `s = K, …, m` sum to one. -/
theorem sum_alpha_eq_one (m K : Nat) (hKm : K ≤ m) :
    (∑ j ∈ range (m - K + 1), cliffordAlpha m (K + j) K) = 1 := by
  refine Eq.trans (sum_congr rfl ?_) (sum_alphaShift_eq_one (m - K))
  intro j hj
  rw [mem_range] at hj
  simp only [cliffordAlpha, alphaShift, show ¬ (K > K + j ∨ K + j > m) by omega,
    show j ≤ m - K by omega, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_add_eq]

theorem sum_alpha_all_s_eq_one (m K : Nat) (hKm : K ≤ m) :
    (∑ s ∈ range (m + 1), cliffordAlpha m s K) = 1 := by
  have hlow : (∑ s ∈ range K, cliffordAlpha m s K) = 0 := by
    refine sum_eq_zero fun s hs => ?_
    simp [cliffordAlpha, mem_range.mp hs]
  rw [show m + 1 = K + (m - K + 1) by omega, sum_range_add, hlow, zero_add]
  exact sum_alpha_eq_one m K hKm

/-! ### Coefficient bounds -/

private theorem coeff_sharp_bound_aux (m a r : Nat) (h : a + 2 * r ≤ m) :
    2 ^ m * (2 ^ a * Nat.choose (a + r) r) ≤ 5 ^ m := by
  have hb : 4 ^ a * Nat.choose (a + r) r ≤ 5 ^ (a + r) := by
    have hs := single_le_sum
      (f := fun j => (1 : Nat) ^ j * 4 ^ (a + r - j) * Nat.choose (a + r) j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show r < a + r + 1 by omega))
    simpa using hs.trans_eq (add_pow (1 : Nat) 4 (a + r)).symm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ = (4 ^ a * Nat.choose (a + r) r) * 4 ^ r * 2 ^ t := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, show (4 : Nat) ^ a = 2 ^ a * 2 ^ a from
        Nat.mul_pow 2 2 a]
      ring
    _ ≤ 5 ^ (a + r) * 5 ^ r * 5 ^ t :=
      Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide) _))
        (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add, show a + r + r = a + 2 * r by omega]

private theorem natAbs_signed_prod (e x y : Nat) :
    ((-1 : Int) ^ e * (x : Int) * (y : Int)).natAbs = x * y := by
  simp [Int.natAbs_mul, Int.natAbs_pow]

theorem abs_alpha_sharp_bound (m s K : Nat) :
    2 ^ m * (cliffordAlpha m s K).natAbs ≤ 5 ^ m := by
  unfold cliffordAlpha
  split
  · simp
  · rw [natAbs_signed_prod]
    exact coeff_sharp_bound_aux m (m - s) ((s - K) / 2) (by omega)

theorem abs_beta_sharp_bound (m s L : Nat) :
    2 ^ m * (cliffordBeta m s L).natAbs ≤ 5 ^ m := by
  unfold cliffordBeta
  split
  · simp
  · rw [natAbs_signed_prod]
    exact coeff_sharp_bound_aux m s ((m - s - L) / 2) (by omega)

private theorem le_three_pow {x m : Nat} (h : 2 ^ m * x ≤ 5 ^ m) : x ≤ 3 ^ m := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ m)
  rw [← Nat.mul_pow]
  exact h.trans (Nat.pow_le_pow_left (by decide) _)

theorem abs_alpha_le_three_pow (m s K : Nat) :
    (cliffordAlpha m s K).natAbs ≤ 3 ^ m :=
  le_three_pow (abs_alpha_sharp_bound m s K)

theorem abs_beta_le_three_pow (m s L : Nat) :
    (cliffordBeta m s L).natAbs ≤ 3 ^ m :=
  le_three_pow (abs_beta_sharp_bound m s L)

theorem abs_alpha_le_pow2_two_m (m s K : Nat) :
    (cliffordAlpha m s K).natAbs ≤ 2 ^ (2 * m) := by
  rw [Nat.pow_mul]
  exact (abs_alpha_le_three_pow m s K).trans (Nat.pow_le_pow_left (by decide) _)

theorem abs_beta_le_pow2_two_m (m s L : Nat) :
    (cliffordBeta m s L).natAbs ≤ 2 ^ (2 * m) := by
  rw [Nat.pow_mul]
  exact (abs_beta_le_three_pow m s L).trans (Nat.pow_le_pow_left (by decide) _)

/-! ### Krawtchouk triangular transformation for `m = 1, …, 4` -/

/-- Binary Krawtchouk polynomial of degree `K` at `L` with parameter `n`. -/
def krawtchouk (K L n : Nat) : Int :=
  ∑ r ∈ range (K + 1), (-1 : Int) ^ r * ↑(Nat.choose L r) * ↑(Nat.choose (n - L) (K - r))

/-- Integer-scaled Clifford-Fierz matrix `2^m · W_{L, K}`. -/
def fierzWInt (m L K : Nat) : Int :=
  (-1 : Int) ^ (K * (K - 1) / 2 + K * (m - L)) * krawtchouk K L (2 * m + 1)

/-- Test `W_int α = 2^m β` for every pair `s, L ≤ m`, including `L > m - s`. -/
def checkFierzMatrixTriangular (m : Nat) : Bool :=
  (List.range (m + 1)).all fun s =>
    (List.range (m + 1)).all fun L =>
      (∑ K ∈ range (s + 1), fierzWInt m L K * cliffordAlpha m s K) ==
        ↑(2 ^ m : Nat) * cliffordBeta m s L

theorem fierz_krawtchouk_triangular_m1_to_m4 :
    checkFierzMatrixTriangular 1 = true ∧ checkFierzMatrixTriangular 2 = true ∧
    checkFierzMatrixTriangular 3 = true ∧ checkFierzMatrixTriangular 4 = true := by
  decide

/-- Entrywise version of the finite triangular check, with its range explicit. -/
theorem fierz_triangular_entry (m s L : Nat) (hm : 1 ≤ m) (hm' : m ≤ 4)
    (hs : s ≤ m) (hL : L ≤ m) :
    (∑ K ∈ range (s + 1), fierzWInt m L K * cliffordAlpha m s K) =
      ↑(2 ^ m : Nat) * cliffordBeta m s L := by
  obtain ⟨h1, h2, h3, h4⟩ := fierz_krawtchouk_triangular_m1_to_m4
  have h : checkFierzMatrixTriangular m = true := by
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl <;>
      assumption
  simp only [checkFierzMatrixTriangular, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h s (Nat.lt_succ_of_le hs) L (Nat.lt_succ_of_le hL)

/-! ### Concrete four-index tensor crossings -/

/-- Column contraction in grade `k` for `m = 1`. -/
def fColM1 (k : Nat) (x y u v : Fin 2) : Int :=
  if k = 0 then pauli2 0 x u * pauli2 0 y v
  else if k = 1 then
    matX x u * matX y v + matZ x u * matZ y v + matJ x u * (-matJ y v)
  else 0

/-- Row contraction for `m = 1`, using `C₁⁻¹ = -C₁`. -/
def fRowM1 (L : Nat) (x y u v : Fin 2) : Int :=
  if L = 0 then intertwinerC1 x y * (-intertwinerC1 v u)
  else if L = 1 then
    let cInv := -intertwinerC1
    (matX * intertwinerC1) x y * (cInv * matX) v u +
      (matZ * intertwinerC1) x y * (cInv * matZ) v u +
      (matJ * intertwinerC1) x y * (cInv * -matJ) v u
  else 0

/-- Twice the column expansion of piece `s` for `m = 1`. -/
def q2ColM1 (s : Nat) (x y u v : Fin 2) : Int :=
  ∑ K ∈ range (s + 1), cliffordAlpha 1 s K * fColM1 K x y u v

/-- Twice the row expansion of piece `s` for `m = 1`. -/
def q2RowM1 (s : Nat) (x y u v : Fin 2) : Int :=
  ∑ L ∈ range (1 - s + 1), cliffordBeta 1 s L * fRowM1 L x y u v

/-- Twice the singlet projector. -/
def twoPSingletM1 (x y u v : Fin 2) : Int :=
  (if x = u ∧ y = v then 1 else 0) - swapTensor x y u v

theorem cl3_m1_exact_4tensor_crossing (x y u v : Fin 2) :
    q2ColM1 0 x y u v = q2RowM1 0 x y u v ∧
    q2ColM1 1 x y u v = q2RowM1 1 x y u v ∧
    q2ColM1 0 x y u v = 2 * (if x = u ∧ y = v then 1 else 0) ∧
    q2ColM1 1 x y u v = -2 * twoPSingletM1 x y u v ∧
    q2ColM1 0 x y u v + q2ColM1 1 x y u v = 2 * swapTensor x y u v := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide

/-- A blade and its inverse carry the same sign, so their product only needs the Pauli index. -/
def bladeColM2 (mask : Nat) (x y u v : Fin 4) : Int :=
  let p := (bladeSpec 2 mask).2
  pauliTensor 2 p x u * pauliTensorInv 2 p y v

/-- Column contraction of all five-bit masks of grade `k`. -/
def fColM2 (k : Nat) (x y u v : Fin 4) : Int :=
  ∑ mask ∈ (range 32).filter (fun i => popcount 5 i = k), bladeColM2 mask x y u v

/-- Row contraction `(G C₂)[x,y] (C₂⁻¹ G⁻¹)[v,u]` of a blade. -/
def bladeRowM2 (mask : Nat) (x y u v : Fin 4) : Int :=
  let p := (bladeSpec 2 mask).2
  (pauliTensor 2 p * intertwinerC2) x y * (-intertwinerC2 * pauliTensorInv 2 p) v u

/-- Row contraction of all five-bit masks of grade `L`. -/
def fRowM2 (L : Nat) (x y u v : Fin 4) : Int :=
  ∑ mask ∈ (range 32).filter (fun i => popcount 5 i = L), bladeRowM2 mask x y u v

/-- Four times the column expansion of piece `s` for `m = 2`. -/
def q4ColM2 (s : Nat) (x y u v : Fin 4) : Int :=
  ∑ K ∈ range (s + 1), cliffordAlpha 2 s K * fColM2 K x y u v

/-- Four times the row expansion of piece `s` for `m = 2`. -/
def q4RowM2 (s : Nat) (x y u v : Fin 4) : Int :=
  ∑ L ∈ range (2 - s + 1), cliffordBeta 2 s L * fRowM2 L x y u v

/-- The three symplectic Brauer pieces for `m = 2`. -/
def sp4Piece (s : Nat) (x y u v : Fin 4) : Int :=
  let id4 : Int := if x = u ∧ y = v then 1 else 0
  let kk := intertwinerC2 x y * intertwinerC2 u v
  if s = 0 then id4
  else if s = 1 then swapTensor x y u v - id4 + kk
  else -kk

/-- Compare both contractions to each piece and check the total on all `4^4` entries. -/
def checkCl5EqualsSp4All256 : Bool :=
  (List.finRange 4).all fun x =>
    (List.finRange 4).all fun y =>
      (List.finRange 4).all fun u =>
        (List.finRange 4).all fun v =>
          (List.range 3).all (fun s =>
            q4ColM2 s x y u v == 4 * sp4Piece s x y u v &&
            q4RowM2 s x y u v == 4 * sp4Piece s x y u v) &&
          sp4Piece 0 x y u v + sp4Piece 1 x y u v + sp4Piece 2 x y u v == swapTensor x y u v

theorem cl5_m2_exact_4tensor_equals_sp4 : checkCl5EqualsSp4All256 = true := by
  decide

/-- Both expansions agree with the symplectic formula at each of the three grades. -/
theorem cl5_m2_crossing_entry (s : Nat) (hs : s ≤ 2) (x y u v : Fin 4) :
    q4ColM2 s x y u v = 4 * sp4Piece s x y u v ∧
    q4RowM2 s x y u v = 4 * sp4Piece s x y u v := by
  have h := cl5_m2_exact_4tensor_equals_sp4
  simp only [checkCl5EqualsSp4All256, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, List.mem_range, beq_iff_eq] at h
  exact (h x y u v).1 s (Nat.lt_succ_of_le hs)

theorem sp4_three_piece_reconstructs_swap (x y u v : Fin 4) :
    sp4Piece 0 x y u v + sp4Piece 1 x y u v + sp4Piece 2 x y u v = swapTensor x y u v := by
  simp [sp4Piece]
  omega

/-- The three binomial products at `m = 2` are `16, 36, 16`; compare `36` with `49` and `64`. -/
theorem cl5_sp4_max_rc_36_beats_singlet_sq_and_quat :
    let r0 := Nat.choose 5 0 + Nat.choose 5 1 + Nat.choose 5 2
    let c0 := Nat.choose 5 0
    let r1 := Nat.choose 5 0 + Nat.choose 5 1
    let c1 := Nat.choose 5 0 + Nat.choose 5 1
    let r2 := Nat.choose 5 0
    let c2 := Nat.choose 5 0 + Nat.choose 5 1 + Nat.choose 5 2
    r0 = 16 ∧ c0 = 1 ∧ r1 = 6 ∧ c1 = 6 ∧ r2 = 1 ∧ c2 = 16 ∧
    r0 * c0 = 16 ∧ r1 * c1 = 36 ∧ r2 * c2 = 16 ∧
    36 < 49 ∧ 36 < 64 := by
  decide

end Papers.real_clifford_fierz_crossing.CliffordFierzIdentity
