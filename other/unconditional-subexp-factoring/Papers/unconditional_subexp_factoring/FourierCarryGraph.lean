module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.BaileyFFT
public import Papers.unconditional_subexp_factoring.MergedBaileyGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Pure 2-Layer `6.00 d + O(d^(2/3))` Fourier-Carry Parsimonious Factoring BTN

This module formalizes the pure 2-layer complete-bipartite Fourier-Carry factoring
Boolean Tensor Network built directly on `Papers.unconditional_subexp_factoring.MergedBailey.BTN`
and
`Papers.unconditional_subexp_factoring.BaileyFFT`:

1. **Bit-Length Partitioning (`2^j <= a < 2^(j+1)`, `b < 2^(d - j)`):**
   Eliminates the `1 < p < N` chain completely (`j in {1, ..., d - 2}` guarantees
   `2 <= p < 2^(d - 1) <= N`), halves the transform length to `d <= L * k` with
   `La + Lb - 1 <= L` unconditionally, and achieves tight carry bound `bCarry = min(La, Lb) * 2^k`.
2. **Pure 2-Layer Complete Bipartite Topology (`FCVertex`, `FCEdge`):**
   - Color 0 (`false`): `3 * L2` vertices `{Fwd1(A, i), Fwd1(B, i), Fwd1(K, i)}` (`deg = L1 * w`).
   - Color 1 (`true`): `L1` vertices `{M_t}` (`deg = 3 * L2 * w`).
   - ZERO `Pin`, ZERO `Inv2`, ZERO `Carry`, ZERO `Subdiv`, ZERO `Chain` vertices or edges!
   - Strict 2-coloring (`fc_isProperTwoColoring`), exact edge count `3 * L * w`,
     exact max degree `3 * L2 * w`, and parallel edge multiplicity `<= w`.
3. **Spec-Honest Strictly Local Predicates & Exact Parsimony:**
   - `Fwd1(st, i)` verifies canonical `< 2^m + 1` binary encodings, applies the exact
     bijective inverse `L1`-point DFT `fcInvFwd1`, and checks all limb bounds, MSB bit `j`,
     and arbitrary multi-limb MSB prefix `(prefLen, prefVal)` strictly locally.
   - `M_t` applies `fcFwd2` and checks `aHat * bHat = NHat + (2^k - omega^r) * KHat (mod 2^m + 1)`.
   - `fourierCarryFactor_parsimonious`: exact bijection giving
     `Z(G_j) = #{p in [2^j, 2^(j+1)) : p | N /\ p / 2^(d - prefLen) = prefVal}`.
   - `fourierCarryFactor_sum_j_eq_all_divisors`: summing `Z(G_j)` over `1 <= j <= d - 2`
     gives the exact count of ALL nontrivial divisors `1 < p < N` matching prefix `(prefLen,
     prefVal)`.
4. **Unconditional Asymptotic Schedules:**
   - `fcOptimalParams` (`L ~ d^(1/3)`): for ALL `d >= 2^10`, `edgeCount <= 6*d + 4*d^(2/3)`,
     `edgeCount < 7*d`, `maxDeg^10 <= edgeCount^9`, `maxDeg <= ceil(edgeCount^(9/10))`;
     and for ALL `d >= 2^18`, `edgeCount < 6.1 * d` (`10 * edgeCount < 61 * d`).
   - `fcLowDegParams` (`delta_0 = 1/4` regime, `L ~ d^(1/2) / log_2 d`): for ALL `d >= 2^16`,
     `64 * edgeCount < 385 * d` (`< 6.02 * d`), `maxDeg <= 14 * d^(3/4) * sqrt(log_2 d)`,
     and parallel multiplicity `w <= 10 * sqrt(d) * log_2 d`.
-/

public section

namespace Papers.unconditional_subexp_factoring.FourierCarryBTN

open scoped BigOperators
open Papers.unconditional_subexp_factoring.BaileyFFT
open Papers.unconditional_subexp_factoring.MergedBailey
open Papers.unconditional_subexp_factoring.BaileyFFT.MergedBaileyParams
  (dft cyclicConv geom_sum_pow_two_eq_prod exists_odd_mul_two_pow)

/-! ### 1. Parameter Bundle and Composite-Ring `2^nu`-Point DFT Algebra -/

/-- Valid parameter bundle for the `j`-partitioned 2-layer Fourier-Carry factoring BTN
over the generalized Fermat ring `Z / (2^m + 1)`. -/
structure FourierCarryParams where
  /-- Input integer bit-length `d`. -/
  d : ℕ
  /-- Bit-length slice index `j` (`2^j <= p < 2^(j+1)`). -/
  j : ℕ
  /-- Binary logarithm `mu` of DFT transform length `L = 2^mu`. -/
  μ : ℕ
  /-- Bit-width `k` of each input limb. -/
  k : ℕ
  /-- Fermat modulus exponent `m` (modulus is `2^m + 1`). -/
  m : ℕ
  hd : 3 ≤ d
  hj1 : 1 ≤ j
  hjd : j ≤ d - 2
  hμ : 2 ≤ μ
  hk : 1 ≤ k
  hLk : d ≤ 2 ^ μ * k
  hm_bound : min (1 + j / k) ((d - j + k - 1) / k) * 2 ^ (2 * k) ≤ 2 ^ m
  hm_ge4 : 4 ≤ m
  hm_dvd : 2 ^ (μ - 1) ∣ m

namespace FourierCarryParams

/-- DFT transform length `2^mu`. -/
@[expose] def L (P : FourierCarryParams) : ℕ := 2 ^ P.μ
/-- Half of the DFT transform length `2^(mu - 1)`. -/
@[expose] def halfL (P : FourierCarryParams) : ℕ := 2 ^ (P.μ - 1)
/-- Stage-1 DFT column length `2^((mu + 1) / 2)`. -/
def L1 (P : FourierCarryParams) : ℕ := 2 ^ ((P.μ + 1) / 2)
/-- Stage-2 DFT row length `2^(mu / 2)`. -/
def L2 (P : FourierCarryParams) : ℕ := 2 ^ (P.μ / 2)
/-- Number of `k`-bit limbs needed for factor `a`. -/
@[expose] def La (P : FourierCarryParams) : ℕ := 1 + P.j / P.k
/-- Number of `k`-bit limbs needed for factor `b`. -/
def Lb (P : FourierCarryParams) : ℕ := (P.d - P.j + P.k - 1) / P.k
/-- Tight upper bound `min(La, Lb) * 2^k` on carries. -/
def bCarry (P : FourierCarryParams) : ℕ := min P.La P.Lb * 2 ^ P.k
/-- Fermat-type modulus `2^m + 1`. -/
@[expose] def mod (P : FourierCarryParams) : ℕ := 2 ^ P.m + 1
/-- Primitive root shift exponent `m / (L / 2)`. -/
def r (P : FourierCarryParams) : ℕ := P.m / P.halfL
/-- Bit-width `m + 1` for encoding residues mod `2^m + 1`. -/
@[expose] def w (P : FourierCarryParams) : ℕ := P.m + 1

instance (P : FourierCarryParams) : NeZero P.mod := ⟨Nat.succ_ne_zero _⟩

lemma two_mul_halfL (P : FourierCarryParams) : 2 * P.halfL = P.L := by
  unfold halfL L
  rw [← pow_succ', show P.μ - 1 + 1 = P.μ by have := P.hμ; omega]

lemma halfL_pos (P : FourierCarryParams) : 0 < P.halfL := Nat.two_pow_pos _
lemma L_pos (P : FourierCarryParams) : 0 < P.L := Nat.two_pow_pos _
lemma L1_pos (P : FourierCarryParams) : 0 < P.L1 := Nat.two_pow_pos _
lemma L2_pos (P : FourierCarryParams) : 0 < P.L2 := Nat.two_pow_pos _
lemma La_pos (P : FourierCarryParams) : 0 < P.La := Nat.add_pos_left Nat.one_pos _

lemma Lb_pos (P : FourierCarryParams) : 0 < P.Lb := by
  unfold Lb
  have := P.hjd; have := P.hd; have := P.hk
  exact Nat.div_pos (by omega) P.hk

lemma two_le_L1 (P : FourierCarryParams) : 2 ≤ P.L1 := by
  unfold L1
  have h1 : 1 ≤ (P.μ + 1) / 2 := by have := P.hμ; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ((P.μ + 1) / 2) := Nat.pow_le_pow_right (by norm_num) h1

lemma two_le_L2 (P : FourierCarryParams) : 2 ≤ P.L2 := by
  unfold L2
  have h1 : 1 ≤ P.μ / 2 := by have := P.hμ; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (P.μ / 2) := Nat.pow_le_pow_right (by norm_num) h1

lemma L1_mul_L2 (P : FourierCarryParams) : P.L1 * P.L2 = P.L := by
  unfold L1 L2 L
  rw [← pow_add]
  congr 1; omega

lemma L2_mul_L1 (P : FourierCarryParams) : P.L2 * P.L1 = P.L := by
  rw [mul_comm, P.L1_mul_L2]

lemma L2_sq_le_L (P : FourierCarryParams) : P.L2 ^ 2 ≤ P.L := by
  unfold L2 L
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L_le_L1_sq (P : FourierCarryParams) : P.L ≤ P.L1 ^ 2 := by
  unfold L1 L
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L1_le_two_mul_L2 (P : FourierCarryParams) : P.L1 ≤ 2 * P.L2 := by
  unfold L1 L2
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L2_le_L1 (P : FourierCarryParams) : P.L2 ≤ P.L1 := by
  unfold L1 L2
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma four_le_L (P : FourierCarryParams) : 4 ≤ P.L := by
  unfold L
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) P.hμ

lemma two_le_halfL (P : FourierCarryParams) : 2 ≤ P.halfL := by
  have := P.two_mul_halfL; have := P.four_le_L; omega

lemma r_mul_halfL (P : FourierCarryParams) : P.r * P.halfL = P.m :=
  Nat.div_mul_cancel P.hm_dvd

lemma mod_le_two_pow_w (P : FourierCarryParams) : P.mod ≤ 2 ^ P.w := by
  unfold mod w
  rw [pow_succ']
  have : 1 ≤ 2 ^ P.m := Nat.one_le_two_pow
  omega

lemma j_lt_La_mul_k (P : FourierCarryParams) : P.j < P.La * P.k := by
  unfold La
  have h1 := Nat.div_add_mod P.j P.k
  have h2 := Nat.mod_lt P.j P.hk
  rw [Nat.add_mul, one_mul, mul_comm (P.j / P.k) P.k]
  omega

lemma d_sub_j_le_Lb_mul_k (P : FourierCarryParams) : P.d - P.j ≤ P.Lb * P.k := by
  unfold Lb
  have h1 := Nat.div_add_mod (P.d - P.j + P.k - 1) P.k
  have h2 := Nat.mod_lt (P.d - P.j + P.k - 1) P.hk
  rw [mul_comm] at h1
  omega

/-- **Zero-Wrap Limb Budget:** `d <= L * k` alone unconditionally implies `La + Lb - 1 <= L`
for EVERY bit-length slice `1 <= j <= d - 2`! -/
lemma La_add_Lb_sub_one_le_L (P : FourierCarryParams) : P.La + P.Lb - 1 ≤ P.L := by
  unfold La Lb L
  set q1 := P.j / P.k
  set r1 := P.j % P.k
  set q2 := (P.d - P.j) / P.k
  set r2 := (P.d - P.j) % P.k
  have h1 : P.k * q1 + r1 = P.j := Nat.div_add_mod P.j P.k
  have h2 : P.k * q2 + r2 = P.d - P.j := Nat.div_add_mod (P.d - P.j) P.k
  have hr1 : r1 < P.k := Nat.mod_lt P.j P.hk
  have hr2 : r2 < P.k := Nat.mod_lt (P.d - P.j) P.hk
  have hdj : P.j + (P.d - P.j) = P.d := by have := P.hjd; have := P.hd; omega
  have hLk : P.d ≤ 2 ^ P.μ * P.k := P.hLk
  have hLb_eq : (P.d - P.j + P.k - 1) / P.k = if r2 = 0 then q2 else q2 + 1 := by
    by_cases hr : r2 = 0
    · simp only [hr, ↓reduceIte]
      have hnum : P.d - P.j + P.k - 1 = (P.k - 1) + P.k * q2 := by omega
      rw [hnum, Nat.add_mul_div_left _ _ P.hk, Nat.div_eq_of_lt (by omega : P.k -
        1 < P.k), zero_add]
    · simp only [hr, ↓reduceIte]
      have hnum : P.d - P.j + P.k - 1 = (r2 - 1) + P.k * (q2 + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [hnum, Nat.add_mul_div_left _ _ P.hk, Nat.div_eq_of_lt (by omega : r2 - 1 < P.k), zero_add]
  have hsum_d : (q1 + q2) * P.k + r1 + r2 = P.d := by
    calc (q1 + q2) * P.k + r1 + r2 = (P.k * q1 + r1) + (P.k * q2 + r2) := by ring
      _ = P.j + (P.d - P.j) := by rw [h1, h2]
      _ = P.d := hdj
  rw [hLb_eq]
  split_ifs with hr
  · have hmul : (q1 + q2) * P.k ≤ 2 ^ P.μ * P.k := by omega
    have hle : q1 + q2 ≤ 2 ^ P.μ := Nat.le_of_mul_le_mul_right hmul P.hk
    change 1 + q1 + q2 - 1 ≤ 2 ^ P.μ
    have heq : 1 + q1 + q2 - 1 = q1 + q2 := by
      rw [Nat.add_comm 1 q1, Nat.add_assoc, Nat.add_comm 1 q2, ← Nat.add_assoc, Nat.add_sub_cancel]
    rw [heq]; exact hle
  · have hmul : (q1 + q2) * P.k < 2 ^ P.μ * P.k := by omega
    have hlt : q1 + q2 < 2 ^ P.μ := Nat.lt_of_mul_lt_mul_right hmul
    change 1 + q1 + (q2 + 1) - 1 ≤ 2 ^ P.μ
    have heq : 1 + q1 + (q2 + 1) - 1 = q1 + q2 + 1 := by
      rw [Nat.add_comm 1 q1, ← Nat.add_assoc, Nat.add_sub_cancel]; ring
    rw [heq]; exact hlt

lemma La_le_L (P : FourierCarryParams) : P.La ≤ P.L := by
  have := P.La_add_Lb_sub_one_le_L; have := P.Lb_pos; omega

lemma Lb_le_L (P : FourierCarryParams) : P.Lb ≤ P.L := by
  have := P.La_add_Lb_sub_one_le_L; have := P.La_pos; omega

lemma min_La_Lb_le_halfL (P : FourierCarryParams) : min P.La P.Lb ≤ P.halfL := by
  have h1 := P.La_add_Lb_sub_one_le_L
  have h2 := P.two_mul_halfL
  have := P.La_pos; have := P.Lb_pos
  omega

lemma B_carry_pos (P : FourierCarryParams) : 0 < P.bCarry := by
  unfold bCarry
  have h1 : 0 < min P.La P.Lb := lt_min P.La_pos P.Lb_pos
  have h2 : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
  exact Nat.mul_pos h1 h2

lemma B_carry_lt_mod (P : FourierCarryParams) : P.bCarry < P.mod := by
  unfold bCarry mod
  have hm := P.hm_bound
  change min P.La P.Lb * 2 ^ (2 * P.k) ≤ 2 ^ P.m at hm
  have hpow : 2 ^ P.k ≤ 2 ^ (2 * P.k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : min P.La P.Lb * 2 ^ P.k ≤ min P.La P.Lb * 2 ^ (2 * P.k) :=
    Nat.mul_le_mul_left _ hpow
  omega

lemma two_pow_k_lt_mod (P : FourierCarryParams) : 2 ^ P.k < P.mod := by
  have h1 : 1 ≤ min P.La P.Lb := Nat.le_min.mpr ⟨P.La_pos, P.Lb_pos⟩
  have h2 : 2 ^ P.k ≤ P.bCarry := by
    unfold bCarry
    exact Nat.le_mul_of_pos_left _ h1
  exact lt_of_le_of_lt h2 P.B_carry_lt_mod

/-- Principal `L`-th root of unity `omega = 2^(m / halfL)` in `ZMod (2^m + 1)`. -/
def ω (P : FourierCarryParams) : ZMod P.mod := (2 : ZMod P.mod) ^ P.r

/-- Inverse root `omega_inv = omega^(L - 1)` in `ZMod (2^m + 1)`. -/
def ωInv (P : FourierCarryParams) : ZMod P.mod := P.ω ^ (P.L - 1)

/-- Explicit inverse of `2^nu` in `ZMod (2^m + 1)`. -/
def pow2Inv (P : FourierCarryParams) (ν : ℕ) : ZMod P.mod :=
  (-((2 : ZMod P.mod) ^ (P.m - 1))) ^ ν

/-- Multiplicative inverse of `L = 2^mu` in `ZMod (2^m + 1)`. -/
def lInv (P : FourierCarryParams) : ZMod P.mod := P.pow2Inv P.μ
/-- Multiplicative inverse of `L1` in `ZMod (2^m + 1)`. -/
def l1Inv (P : FourierCarryParams) : ZMod P.mod := P.pow2Inv ((P.μ + 1) / 2)

lemma two_pow_m_eq_neg_one (P : FourierCarryParams) : (2 : ZMod P.mod) ^ P.m = -1 := by
  have h0 : ((2 ^ P.m + 1 : ℕ) : ZMod P.mod) = 0 := ZMod.natCast_self P.mod
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma ω_pow_halfL (P : FourierCarryParams) : P.ω ^ P.halfL = -1 := by
  unfold ω
  rw [← pow_mul, P.r_mul_halfL]
  exact P.two_pow_m_eq_neg_one

lemma ω_pow_L (P : FourierCarryParams) : P.ω ^ P.L = 1 := by
  rw [← P.two_mul_halfL, mul_comm, pow_mul, P.ω_pow_halfL]
  norm_num

lemma ω_mul_ω_inv (P : FourierCarryParams) : P.ω * P.ωInv = 1 := by
  unfold ωInv
  rw [← pow_succ', show P.L - 1 + 1 = P.L by have := P.L_pos; omega]
  exact P.ω_pow_L

lemma ω_inv_pow_halfL (P : FourierCarryParams) : P.ωInv ^ P.halfL = -1 := by
  unfold ωInv
  rw [← pow_mul, mul_comm, pow_mul, P.ω_pow_halfL]
  have hodd : Odd (P.L - 1) := by
    have h1 := P.two_mul_halfL; have h2 := P.two_le_halfL
    exact ⟨P.halfL - 1, by omega⟩
  exact hodd.neg_one_pow

lemma ω_inv_pow_L (P : FourierCarryParams) : P.ωInv ^ P.L = 1 := by
  rw [← P.two_mul_halfL, mul_comm, pow_mul, P.ω_inv_pow_halfL]
  norm_num

lemma pow_mod_L_of_pow_L_eq_one (P : FourierCarryParams) {ζ : ZMod P.mod}
    (hζ : ζ ^ P.L = 1) (n : ℕ) : ζ ^ (n % P.L) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n P.L]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

lemma pow2_mul_pow2Inv (P : FourierCarryParams) (ν : ℕ) :
    ((2 ^ ν : ℕ) : ZMod P.mod) * P.pow2Inv ν = 1 := by
  unfold pow2Inv
  push_cast
  rw [← mul_pow]
  have hstep : (2 : ZMod P.mod) * -((2 : ZMod P.mod) ^ (P.m - 1)) = 1 := by
    have hm1 : P.m - 1 + 1 = P.m := by have := P.hm_ge4; omega
    calc (2 : ZMod P.mod) * -((2 : ZMod P.mod) ^ (P.m - 1))
        = -((2 : ZMod P.mod) ^ (P.m - 1 + 1)) := by rw [pow_succ']; ring
      _ = -((2 : ZMod P.mod) ^ P.m) := by rw [hm1]
      _ = -(-1) := by rw [P.two_pow_m_eq_neg_one]
      _ = 1 := by ring
  rw [hstep, one_pow]

/-- Generic `2^nu`-point DFT orthogonality in composite Fermat ring `ZMod (2^m + 1)`. -/
lemma dft_orthogonality_pow2 (P : FourierCarryParams) {ν : ℕ} (hν : 1 ≤ ν)
    {ζ : ZMod P.mod} (hζ : ζ ^ (2 ^ (ν - 1)) = -1)
    {n : ℕ} (hn0 : 0 < n) (hnL : n < 2 ^ ν) :
    ∑ t : Fin (2 ^ ν), (ζ ^ n) ^ t.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (ζ ^ n) ^ t), geom_sum_pow_two_eq_prod]
  obtain ⟨s, u, hu, hnu⟩ := exists_odd_mul_two_pow hn0
  have hs_lt : s < ν := by
    by_contra hge
    have hge' : ν ≤ s := not_lt.mp hge
    have h1 : 2 ^ ν ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hge'
    have hu1 : 1 ≤ u := by obtain ⟨c, rfl⟩ := hu; omega
    have : 2 ^ ν ≤ n := by rw [hnu]; exact le_trans h1 (Nat.le_mul_of_pos_right _ hu1)
    omega
  set idx := ν - 1 - s
  have hidx : idx ∈ Finset.range ν := Finset.mem_range.mpr (by omega)
  refine Finset.prod_eq_zero hidx ?_
  have hexp : n * 2 ^ idx = 2 ^ (ν - 1) * u := by
    rw [hnu]
    calc 2 ^ s * u * 2 ^ idx = (2 ^ s * 2 ^ idx) * u := by ring
      _ = 2 ^ (s + idx) * u := by rw [← pow_add]
      _ = 2 ^ (ν - 1) * u := by congr 2; omega
  rw [← pow_mul, hexp, pow_mul, hζ, hu.neg_one_pow]
  ring

/-- Generic `2^nu`-point DFT inversion in `ZMod (2^m + 1)`.
Works in BOTH forward-then-inverse and inverse-then-forward directions by swapping `(ζ, ζ_inv)`. -/
theorem idft_dft_pow2 (P : FourierCarryParams) {ν : ℕ} (hν : 1 ≤ ν)
    {ζ ζ_inv : ZMod P.mod} (hmul : ζ * ζ_inv = 1)
    (hζ : ζ ^ (2 ^ (ν - 1)) = -1) (hζi : ζ_inv ^ (2 ^ (ν - 1)) = -1)
    (v : Fin (2 ^ ν) → ZMod P.mod) (ell : Fin (2 ^ ν)) :
    P.pow2Inv ν * dft (2 ^ ν) ζ_inv (dft (2 ^ ν) ζ v) ell = v ell := by
  unfold dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (2 ^ ν),
      ∑ k : Fin (2 ^ ν), v j * ζ ^ (k.val * j.val) * ζ_inv ^ (ell.val * k.val) =
        if j = ell then ((2 ^ ν : ℕ) : ZMod P.mod) * v ell else 0 := by
    intro j
    have hfactor :
        ∑ k : Fin (2 ^ ν), v j * ζ ^ (k.val * j.val) * ζ_inv ^ (ell.val * k.val) =
          v j * ∑ k : Fin (2 ^ ν), (ζ ^ j.val * ζ_inv ^ ell.val) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k.val j.val, mul_assoc]
    rw [hfactor]
    by_cases hje : j = ell
    · subst hje
      simp only [↓reduceIte]
      have hone : ζ ^ j.val * ζ_inv ^ j.val = 1 := by
        rw [← mul_pow, hmul, one_pow]
      simp [hone, mul_comm]
    · simp only [hje, ↓reduceIte]
      have hsum0 : ∑ k : Fin (2 ^ ν), (ζ ^ j.val * ζ_inv ^ ell.val) ^ k.val = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hje) with hlt | hgt
        · have hbase : ζ ^ j.val * ζ_inv ^ ell.val = ζ_inv ^ (ell.val - j.val) := by
            have heq : ell.val = j.val + (ell.val - j.val) := by omega
            conv_lhs => rw [heq, pow_add]
            rw [← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]
          rw [hbase]
          exact P.dft_orthogonality_pow2 hν hζi (by omega) (by omega)
        · have hbase : ζ ^ j.val * ζ_inv ^ ell.val = ζ ^ (j.val - ell.val) := by
            have heq : j.val = ell.val + (j.val - ell.val) := by omega
            conv_lhs => rw [heq, pow_add]
            calc ζ ^ ell.val * ζ ^ (j.val - ell.val) * ζ_inv ^ ell.val
                = (ζ ^ ell.val * ζ_inv ^ ell.val) * ζ ^ (j.val - ell.val) := by ring
              _ = 1 * ζ ^ (j.val - ell.val) := by rw [← mul_pow, hmul, one_pow]
              _ = ζ ^ (j.val - ell.val) := one_mul _
          rw [hbase]
          exact P.dft_orthogonality_pow2 hν hζ (by omega) (by omega)
      rw [hsum0, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc P.pow2Inv ν * (((2 ^ ν : ℕ) : ZMod P.mod) * v ell)
      = (((2 ^ ν : ℕ) : ZMod P.mod) * P.pow2Inv ν) * v ell := by ring
    _ = 1 * v ell := by rw [P.pow2_mul_pow2Inv ν]
    _ = v ell := one_mul _

theorem idft_dft (P : FourierCarryParams) (c : Fin P.L → ZMod P.mod) (ell : Fin P.L) :
    P.lInv * dft P.L P.ωInv (dft P.L P.ω c) ell = c ell :=
  P.idft_dft_pow2 (by have := P.hμ; omega) P.ω_mul_ω_inv P.ω_pow_halfL P.ω_inv_pow_halfL c ell

theorem dft_cyclicConv (P : FourierCarryParams) (a b : Fin P.L → ZMod P.mod) (k : Fin P.L) :
    dft P.L P.ω (cyclicConv P.L a b) k = dft P.L P.ω a k * dft P.L P.ω b k := by
  unfold dft cyclicConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      ∑ p : Fin P.L, ∑ ell : Fin P.L,
          ∑ q : Fin P.L, (if (p.val + q.val) % P.L =
            ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) =
      ∑ p : Fin P.L, ∑ q : Fin P.L,
          ∑ ell : Fin P.L, (if (p.val + q.val) % P.L =
            ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  have hinner : ∀ p q : Fin P.L,
      ∑ ell : Fin P.L, (if (p.val + q.val) % P.L =
        ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) =
        (a p * P.ω ^ (k.val * p.val)) * (b q * P.ω ^ (k.val * q.val)) := by
    intro p q
    let ell0 : Fin P.L := ⟨(p.val + q.val) % P.L, Nat.mod_lt _ P.L_pos⟩
    rw [Finset.sum_eq_single ell0]
    · simp only [ell0, ↓reduceIte]
      have hpow : P.ω ^ (k.val * ((p.val + q.val) % P.L)) =
          P.ω ^ (k.val * p.val) * P.ω ^ (k.val * q.val) := by
        rw [← pow_add, ← mul_add, pow_mul', pow_mul',
          P.pow_mod_L_of_pow_L_eq_one P.ω_pow_L (p.val + q.val)]
      rw [hpow]; ring
    · intro ell _ hne
      have hne' : (p.val + q.val) % P.L ≠ ell.val := fun heq => hne (Fin.ext heq.symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ ell0) hmem
  simp_rw [hinner]
  refine Finset.sum_congr rfl (fun p _ => (Finset.mul_sum _ _ _).symm)

/-- Cyclic right-shift `(shiftRight v)(ell) = v((ell + L - 1) % L)`. -/
@[expose]
def shiftRight (P : FourierCarryParams) (v : Fin P.L → ZMod P.mod) (ell : Fin P.L) : ZMod P.mod :=
  v ⟨(ell.val + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩

/-- **Fourier-Carry Shift Theorem:** `DFT(shiftRight v)(r) = omega^r * DFT(v)(r)`. -/
theorem dft_shiftRight (P : FourierCarryParams) (v : Fin P.L → ZMod P.mod) (r : Fin P.L) :
    dft P.L P.ω (P.shiftRight v) r = P.ω ^ r.val * dft P.L P.ω v r := by
  unfold dft shiftRight
  let e : Fin P.L ≃ Fin P.L :=
    { toFun := fun ell => ⟨(ell.val + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩
      invFun := fun u => ⟨(u.val + 1) % P.L, Nat.mod_lt _ P.L_pos⟩
      left_inv := fun ell => by
        ext; dsimp only
        have h1 := ell.isLt; have hL := P.L_pos
        by_cases h0 : ell.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : P.L - 1 < P.L),
            show P.L - 1 + 1 = P.L by omega, Nat.mod_self]
        · have hsub : (ell.val + P.L - 1) % P.L = ell.val - 1 := by
            rw [show ell.val + P.L - 1 = (ell.val - 1) + P.L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show ell.val - 1 + 1 = ell.val by omega, Nat.mod_eq_of_lt h1]
      right_inv := fun u => by
        ext; dsimp only
        have h1 := u.isLt; have hL := P.L_pos
        by_cases hlast : u.val + 1 = P.L
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < P.L),
            show u.val + 1 + P.L - 1 = u.val + P.L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h1] }
  rw [← Equiv.sum_comp e.symm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have h1 : e (e.symm u) = u := e.apply_symm_apply u
  change v (e (e.symm u)) * P.ω ^ (r.val * ((u.val + 1) % P.L)) =
    P.ω ^ r.val * (v u * P.ω ^ (r.val * u.val))
  rw [h1]
  have hpow : P.ω ^ (r.val * ((u.val + 1) % P.L)) = P.ω ^ r.val * P.ω ^ (r.val * u.val) := by
    rw [pow_mul', P.pow_mod_L_of_pow_L_eq_one P.ω_pow_L (u.val + 1), ← pow_mul',
      mul_add, mul_one, pow_add, mul_comm]
  rw [hpow]; ring

/-! ### 2. Bijective Local `L1`-Point Stage-1 DFT & 2-Stage Bailey Factorization -/

/-- Stage-1 input index `i + L2 * u` in `Fin L`. -/
@[expose] def idxIn (P : FourierCarryParams) (i : Fin P.L2) (u : Fin P.L1) : Fin P.L :=
  ⟨i.val + P.L2 * u.val, by
    have := i.isLt; have := u.isLt; have := P.L2_mul_L1; nlinarith⟩

/-- Stage-2 output index `t + L1 * s` in `Fin L`. -/
@[expose] def idxOut (P : FourierCarryParams) (s : Fin P.L2) (t : Fin P.L1) : Fin P.L :=
  ⟨s.val * P.L1 + t.val, by
    have := s.isLt; have := t.isLt; have := P.L2_mul_L1; nlinarith⟩

/-- Input-index bijection `Fin L2 x Fin L1 -> Fin L`. -/
@[expose] def equivIn (P : FourierCarryParams) : Fin P.L2 × Fin P.L1 ≃ Fin P.L where
  toFun p := P.idxIn p.1 p.2
  invFun ell :=
    (⟨ell.val % P.L2, Nat.mod_lt _ P.L2_pos⟩,
     ⟨ell.val / P.L2, Nat.div_lt_of_lt_mul (P.L2_mul_L1.symm ▸ ell.isLt)⟩)
  left_inv p := by
    rcases p with ⟨i, u⟩
    ext
    · simp only [idxIn]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · simp only [idxIn]; rw [Nat.add_mul_div_left _ _ P.L2_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  right_inv ell := by
    ext; simp only [idxIn]; exact Nat.mod_add_div ell.val P.L2

/-- Output-index bijection `Fin L2 x Fin L1 -> Fin L`. -/
@[expose] def equivOut (P : FourierCarryParams) : Fin P.L2 × Fin P.L1 ≃ Fin P.L where
  toFun p := P.idxOut p.1 p.2
  invFun ell :=
    (⟨ell.val / P.L1, Nat.div_lt_of_lt_mul (P.L1_mul_L2.symm ▸ ell.isLt)⟩,
     ⟨ell.val % P.L1, Nat.mod_lt _ P.L1_pos⟩)
  left_inv p := by
    rcases p with ⟨s, t⟩
    ext
    · simp only [idxOut]
      rw [mul_comm s.val P.L1, Nat.mul_add_div P.L1_pos, Nat.div_eq_of_lt t.isLt,
      add_zero]
    · simp only [idxOut]; rw [mul_comm s.val P.L1, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  right_inv ell := by
    ext; simp only [idxOut]; rw [mul_comm]; exact Nat.div_add_mod ell.val P.L1

/-- Stage-1 forward `L1`-point DFT + twiddle on column `i : Fin L2`. -/
def fcFwd1 (P : FourierCarryParams) (col : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (t : Fin P.L1) : ZMod P.mod :=
  (∑ u : Fin P.L1, col u * (P.ω ^ P.L2) ^ (t.val * u.val)) * P.ω ^ (i.val * t.val)

/-- Exact inverse of `fcFwd1` computed strictly locally inside `Fwd1(st, i)`. -/
def fcInvFwd1 (P : FourierCarryParams) (row : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (u : Fin P.L1) : ZMod P.mod :=
  P.l1Inv * ∑ t : Fin P.L1, (row t * P.ωInv ^ (i.val * t.val)) * (P.ωInv ^ P.L2) ^ (u.val * t.val)

/-- Stage-2 forward `L2`-point DFT computed strictly locally inside `M_t`. -/
def fcFwd2 (P : FourierCarryParams) (col : Fin P.L2 → ZMod P.mod) (s : Fin P.L2) : ZMod P.mod :=
  ∑ i : Fin P.L2, col i * (P.ω ^ P.L1) ^ (s.val * i.val)

private lemma ωL2_mul_inv (P : FourierCarryParams) :
    P.ω ^ P.L2 * P.ωInv ^ P.L2 = 1 := by
  rw [← mul_pow, P.ω_mul_ω_inv, one_pow]

private lemma ωL2_pow_halfL1 (P : FourierCarryParams) :
    (P.ω ^ P.L2) ^ (2 ^ ((P.μ + 1) / 2 - 1)) = -1 := by
  rw [← pow_mul]
  have hexp : P.L2 * 2 ^ ((P.μ + 1) / 2 - 1) = P.halfL := by
    unfold L2 halfL
    rw [← pow_add]
    congr 1; have := P.hμ; omega
  rw [hexp]; exact P.ω_pow_halfL

private lemma ωInvL2_pow_halfL1 (P : FourierCarryParams) :
    (P.ωInv ^ P.L2) ^ (2 ^ ((P.μ + 1) / 2 - 1)) = -1 := by
  rw [← pow_mul]
  have hexp : P.L2 * 2 ^ ((P.μ + 1) / 2 - 1) = P.halfL := by
    unfold L2 halfL
    rw [← pow_add]
    congr 1; have := P.hμ; omega
  rw [hexp]; exact P.ω_inv_pow_halfL

/-- Left inverse: `fcInvFwd1 (fcFwd1 col i) i = col`. -/
theorem fcInvFwd1_fcFwd1 (P : FourierCarryParams) (col : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (u : Fin P.L1) :
    P.fcInvFwd1 (P.fcFwd1 col i) i u = col u := by
  unfold fcInvFwd1 fcFwd1 l1Inv
  have hcancel : ∀ t : Fin P.L1,
      (∑ j : Fin P.L1, col j * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val) *
          P.ωInv ^ (i.val * t.val) =
        dft P.L1 (P.ω ^ P.L2) col t := by
    intro t
    rw [mul_assoc, ← mul_pow, P.ω_mul_ω_inv, one_pow, mul_one]
    rfl
  simp_rw [hcancel]
  exact P.idft_dft_pow2 (by have := P.hμ; omega)
    P.ωL2_mul_inv P.ωL2_pow_halfL1 P.ωInvL2_pow_halfL1 col u

/-- Right inverse: `fcFwd1 (fcInvFwd1 row i) i = row` (proving `fcFwd1` is a BIJECTION!). -/
theorem fcFwd1_fcInvFwd1 (P : FourierCarryParams) (row : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (t : Fin P.L1) :
    P.fcFwd1 (P.fcInvFwd1 row i) i t = row t := by
  unfold fcFwd1 fcInvFwd1 l1Inv
  let untwid : Fin P.L1 → ZMod P.mod := fun k => row k * P.ωInv ^ (i.val * k.val)
  have hsum :
      ∑ u : Fin P.L1,
          (P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ωInv ^ P.L2) untwid u) *
            (P.ω ^ P.L2) ^ (t.val * u.val) =
        untwid t := by
    have hfactor :
        ∑ u : Fin P.L1,
            (P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ωInv ^ P.L2) untwid u) *
              (P.ω ^ P.L2) ^ (t.val * u.val) =
          P.pow2Inv ((P.μ +
            1) / 2) * dft P.L1 (P.ω ^ P.L2) (dft P.L1 (P.ωInv ^ P.L2) untwid) t := by
      unfold dft
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hfactor]
    have hmul' : P.ωInv ^ P.L2 * P.ω ^ P.L2 = 1 := by rw [mul_comm]; exact P.ωL2_mul_inv
    exact P.idft_dft_pow2 (by have := P.hμ; omega)
      hmul' P.ωInvL2_pow_halfL1 P.ωL2_pow_halfL1 untwid t
  change (∑ u : Fin P.L1,
      (P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ωInv ^ P.L2) untwid u) *
        (P.ω ^ P.L2) ^ (t.val * u.val)) * P.ω ^ (i.val * t.val) = row t
  rw [hsum]
  change row t * P.ωInv ^ (i.val * t.val) * P.ω ^ (i.val * t.val) = row t
  rw [mul_assoc, ← mul_pow, mul_comm P.ωInv P.ω, P.ω_mul_ω_inv, one_pow, mul_one]

/-- 2-stage Bailey forward identity: `fcFwd2 (fcFwd1 x) = DFT(x)`. -/
theorem fcFwd2_fcFwd1_eq_dft (P : FourierCarryParams) (x : Fin P.L → ZMod P.mod)
    (s : Fin P.L2) (t : Fin P.L1) :
    P.fcFwd2 (fun i => P.fcFwd1 (fun u => x (P.idxIn i u)) i t) s =
      dft P.L P.ω x (P.idxOut s t) := by
  unfold fcFwd2 fcFwd1 dft
  rw [← Equiv.sum_comp P.equivIn, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  change x (P.idxIn i u) * (P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) *
      (P.ω ^ P.L1) ^ (s.val * i.val) =
    x (P.idxIn i u) * P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * u.val))
  have hpow :
      (P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) * (P.ω ^ P.L1) ^ (s.val * i.val) =
        P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * u.val)) := by
    have hexp :
        (s.val * P.L1 + t.val) * (i.val + P.L2 * u.val) =
          (P.L2 * (t.val * u.val) + i.val * t.val + P.L1 * (s.val * i.val)) +
            P.L * (s.val * u.val) := by
      rw [← P.L1_mul_L2]; ring
    rw [hexp, pow_add, pow_mul P.ω P.L, P.ω_pow_L, one_pow, mul_one, pow_add, pow_add]
    simp only [← pow_mul]
  calc x (P.idxIn i u) * (P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) *
        (P.ω ^ P.L1) ^ (s.val * i.val)
      = x (P.idxIn i u) *
          ((P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) * (P.ω ^ P.L1) ^ (s.val * i.val))
            := by
        ring
    _ = x (P.idxIn i u) * P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * u.val)) := by rw [hpow]

/-! ### 3. Zero-Wrap Linear Convolution, Exact Carry Sequence, and Fourier-Carry Equivalence -/

/-- Length-`L` limb vector of `x` in `ZMod P.mod`. -/
@[expose] def limbVec (P : FourierCarryParams) (x : ℕ) : Fin P.L → ZMod P.mod :=
  fun ell => (limbVal P.k x ell.val : ZMod P.mod)

/-- Exact integer linear convolution of two limb tables `(aL, bL)` supported on `[0, La)` and `[0,
Lb)`. -/
@[expose] def natLinConvOf (P : FourierCarryParams) (aL bL : ℕ → ℕ) (ell : ℕ) : ℕ :=
  ∑ p ∈ Finset.range P.La, ∑ q ∈ Finset.range P.Lb, if p + q = ell then aL p * bL q else 0

/-- Exact integer linear convolution of `k`-bit limbs of `(a, b)`. -/
@[expose] def natLinConv (P : FourierCarryParams) (a b : ℕ) (ell : ℕ) : ℕ :=
  P.natLinConvOf (limbVal P.k a) (limbVal P.k b) ell

/-- Tight upper bound `natLinConvOf aL bL ell <= min(La, Lb) * (2^k - 1)^2`. -/
lemma natLinConvOf_le (P : FourierCarryParams) {aL bL : ℕ → ℕ}
    (ha : ∀ p < P.La, aL p < 2 ^ P.k) (hb : ∀ q < P.Lb, bL q < 2 ^ P.k) (ell : ℕ) :
    P.natLinConvOf aL bL ell ≤ min P.La P.Lb * (2 ^ P.k - 1) ^ 2 := by
  unfold natLinConvOf
  by_cases hle : P.La ≤ P.Lb
  · rw [min_eq_left hle]
    calc ∑ p ∈ Finset.range P.La, ∑ q ∈ Finset.range P.Lb, (if p + q = ell then aL p * bL q else 0)
        ≤ ∑ _p ∈ Finset.range P.La, (2 ^ P.k - 1) ^ 2 := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_range] at hp
          by_cases hq : p ≤ ell ∧ ell - p < P.Lb
          · rw [Finset.sum_eq_single (ell - p)]
            · simp only [show p + (ell - p) = ell by omega, ↓reduceIte]
              have h1 : aL p ≤ 2 ^ P.k - 1 := by have := ha p hp; omega
              have h2 : bL (ell - p) ≤ 2 ^ P.k - 1 := by have := hb (ell - p) hq.2; omega
              rw [sq]; exact Nat.mul_le_mul h1 h2
            · intro q _ hne; simp [show p + q ≠ ell by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr hq.2) hnot
          · have h0 : ∑ q ∈ Finset.range P.Lb, (if p + q = ell then aL p * bL q else 0) = 0 := by
              refine Finset.sum_eq_zero (fun q hqm => ?_)
              rw [Finset.mem_range] at hqm
              simp [show p + q ≠ ell by omega]
            rw [h0]; exact Nat.zero_le _
      _ = P.La * (2 ^ P.k - 1) ^ 2 := by simp
  · rw [min_eq_right (le_of_not_ge hle), Finset.sum_comm]
    calc ∑ q ∈ Finset.range P.Lb, ∑ p ∈ Finset.range P.La, (if p + q = ell then aL p * bL q else 0)
        ≤ ∑ _q ∈ Finset.range P.Lb, (2 ^ P.k - 1) ^ 2 := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          rw [Finset.mem_range] at hq
          by_cases hp : q ≤ ell ∧ ell - q < P.La
          · rw [Finset.sum_eq_single (ell - q)]
            · simp only [show ell - q + q = ell by omega, ↓reduceIte]
              have h1 : aL (ell - q) ≤ 2 ^ P.k - 1 := by have := ha (ell - q) hp.2; omega
              have h2 : bL q ≤ 2 ^ P.k - 1 := by have := hb q hq; omega
              rw [sq]; exact Nat.mul_le_mul h1 h2
            · intro p _ hne; simp [show p + q ≠ ell by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr hp.2) hnot
          · have h0 : ∑ p ∈ Finset.range P.La, (if p + q = ell then aL p * bL q else 0) = 0 := by
              refine Finset.sum_eq_zero (fun p hpm => ?_)
              rw [Finset.mem_range] at hpm
              simp [show p + q ≠ ell by omega]
            rw [h0]; exact Nat.zero_le _
      _ = P.Lb * (2 ^ P.k - 1) ^ 2 := by simp

/-- Zero cyclic wrap: `cyclicConv` of limb vectors supported on `[0, La)` and `[0, Lb)` equals
the exact integer linear convolution cast into `ZMod P.mod`. -/
lemma cyclicConv_eq_natLinConvOf (P : FourierCarryParams) (aL bL : Fin P.L → ℕ)
    (ha0 : ∀ p : Fin P.L, P.La ≤ p.val → aL p = 0)
    (hb0 : ∀ q : Fin P.L, P.Lb ≤ q.val → bL q = 0)
    (ell : Fin P.L) :
    cyclicConv P.L (fun p => (aL p : ZMod P.mod)) (fun q => (bL q : ZMod P.mod)) ell =
      (P.natLinConvOf (fun p => if hp : p < P.L then aL ⟨p, hp⟩ else 0)
        (fun q => if hq : q < P.L then bL ⟨q, hq⟩ else 0) ell.val : ZMod P.mod) := by
  unfold cyclicConv natLinConvOf
  push_cast
  have h1 :
      (∑ x : Fin P.L, ∑ y : Fin P.L,
        if (x.val + y.val) % P.L = ell.val then (aL x : ZMod P.mod) * (bL y : ZMod P.mod) else 0) =
      ∑ x ∈ Finset.range P.L, ∑ y ∈ Finset.range P.L,
        if (x + y) % P.L = ell.val then
          (if hx : x < P.L then (aL ⟨x, hx⟩ : ZMod P.mod) else 0) *
          (if hy : y < P.L then (bL ⟨y, hy⟩ : ZMod P.mod) else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun y _ => by simp)
  rw [h1, ← Finset.sum_subset (Finset.range_mono P.La_le_L)]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    have hpL : p < P.L := lt_of_lt_of_le hp P.La_le_L
    simp only [hpL, ↓reduceDIte]
    rw [← Finset.sum_subset (Finset.range_mono P.Lb_le_L)]
    · refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_range] at hq
      have hqL : q < P.L := lt_of_lt_of_le hq P.Lb_le_L
      have hsum_lt : p + q < P.L := by have := P.La_add_Lb_sub_one_le_L; omega
      simp only [hqL, ↓reduceDIte, Nat.mod_eq_of_lt hsum_lt]
    · intro q hqL hqnot
      rw [Finset.mem_range] at hqL hqnot
      have hqb : P.Lb ≤ q := not_lt.mp hqnot
      simp [hqL, hb0 ⟨q, hqL⟩ hqb]
  · intro p hpL hpnot
    rw [Finset.mem_range] at hpL hpnot
    have hpa : P.La ≤ p := not_lt.mp hpnot
    refine Finset.sum_eq_zero (fun q _ => by simp [hpL, ha0 ⟨p, hpL⟩ hpa])

/-- Weighted sum of `natLinConvOf` recovers the exact product of the two `2^k`-ary numbers. -/
lemma sum_natLinConvOf_eq_mul (P : FourierCarryParams) (aL bL : ℕ → ℕ) :
    ∑ ell ∈ Finset.range P.L, P.natLinConvOf aL bL ell * 2 ^ (ell * P.k) =
      (∑ p ∈ Finset.range P.La, aL p * 2 ^ (p * P.k)) *
      (∑ q ∈ Finset.range P.Lb, bL q * 2 ^ (q * P.k)) := by
  unfold natLinConvOf
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      ∑ p ∈ Finset.range P.La, ∑ ell ∈ Finset.range P.L,
          ∑ q ∈ Finset.range P.Lb, (if p + q = ell then aL p * bL q else 0) * 2 ^ (ell * P.k) =
      ∑ p ∈ Finset.range P.La, ∑ q ∈ Finset.range P.Lb,
          ∑ ell ∈ Finset.range P.L, (if p + q = ell then aL p * bL q else 0) * 2 ^ (ell * P.k) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_range] at hp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have hlt : p + q < P.L := by have := P.La_add_Lb_sub_one_le_L; omega
  rw [Finset.sum_eq_single (p + q)]
  · simp only [↓reduceIte, Nat.add_mul, pow_add]; ring
  · intro ell _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot

/-- Exact carry sequence `fcCarrySeq a b n` (`fcCarrySeq 0 = 0`, `fcCarrySeq (n+1) = (c_n + carry_n)
/ 2^k`). -/
@[expose] def fcCarrySeq (P : FourierCarryParams) (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (P.natLinConv a b n + P.fcCarrySeq a b n) / 2 ^ P.k

/-- Every carry in `fcCarrySeq` is strictly less than `bCarry = min(La, Lb) * 2^k`. -/
lemma fcCarrySeq_lt (P : FourierCarryParams) (a b n : ℕ) :
    P.fcCarrySeq a b n < P.bCarry := by
  induction n with
  | zero => exact P.B_carry_pos
  | succ n ih =>
    unfold fcCarrySeq
    have hc : P.natLinConv a b n ≤ min P.La P.Lb * (2 ^ P.k - 1) ^ 2 :=
      P.natLinConvOf_le (fun _ _ => limbVal_lt _ _ _) (fun _ _ => limbVal_lt _ _ _) n
    have h2k_pos : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
    have h2k_ge2 : 2 ≤ 2 ^ P.k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) P.hk
    have hlt_mul : P.natLinConv a b n + P.fcCarrySeq a b n < P.bCarry * 2 ^ P.k := by
      unfold bCarry at ih ⊢
      have hmin_pos : 1 ≤ min P.La P.Lb := Nat.le_min.mpr ⟨P.La_pos, P.Lb_pos⟩
      have hsq : (2 ^ P.k - 1) ^ 2 + 2 ^ P.k ≤ 2 ^ P.k * 2 ^ P.k := by
        zify [show 1 ≤ 2 ^ P.k by omega]
        nlinarith
      calc P.natLinConv a b n + P.fcCarrySeq a b n
          < min P.La P.Lb * (2 ^ P.k - 1) ^ 2 + min P.La P.Lb * 2 ^ P.k := by omega
        _ = min P.La P.Lb * ((2 ^ P.k - 1) ^ 2 + 2 ^ P.k) := by ring
        _ ≤ min P.La P.Lb * (2 ^ P.k * 2 ^ P.k) := Nat.mul_le_mul_left _ hsq
        _ = min P.La P.Lb * 2 ^ P.k * 2 ^ P.k := by ring
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Prefix carry-chain invariant. -/
lemma fcCarrySeq_invariant (P : FourierCarryParams) (a b : ℕ) :
    ∀ n : ℕ,
      ∑ ell ∈ Finset.range n, P.natLinConv a b ell * 2 ^ (ell * P.k) =
        (∑ ell ∈ Finset.range n,
          ((P.natLinConv a b ell + P.fcCarrySeq a b ell) % 2 ^ P.k) * 2 ^ (ell * P.k)) +
        P.fcCarrySeq a b n * 2 ^ (n * P.k) := by
  intro n
  induction n with
  | zero => simp [fcCarrySeq]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hstep :
        P.natLinConv a b n + P.fcCarrySeq a b n =
          (P.natLinConv a b n + P.fcCarrySeq a b n) % 2 ^ P.k +
          P.fcCarrySeq a b (n + 1) * 2 ^ P.k := by
      have hdef : P.fcCarrySeq a b (n + 1) = (P.natLinConv a b n + P.fcCarrySeq a b n) / 2 ^ P.k :=
        rfl
      rw [hdef]
      have := Nat.div_add_mod (P.natLinConv a b n + P.fcCarrySeq a b n) (2 ^ P.k)
      linarith
    have hmul :
        (P.natLinConv a b n + P.fcCarrySeq a b n) * 2 ^ (n * P.k) =
          ((P.natLinConv a b n + P.fcCarrySeq a b n) % 2 ^ P.k) * 2 ^ (n * P.k) +
          P.fcCarrySeq a b (n + 1) * 2 ^ ((n + 1) * P.k) := by
      conv_lhs => rw [hstep]
      rw [add_mul, show (n + 1) * P.k = n * P.k + P.k by ring, pow_add]; ring
    linarith

/-- Forward carry-chain exactness: if `a < 2^(j+1)`, `b < 2^(d-j)`, `a * b = N < 2^d`, then
`fcCarrySeq a b L = 0` and `natLinConv + carry_in = N_ell + 2^k * carry_out` at every `ell < L`. -/
lemma fcCarrySeq_exact_of_mul (P : FourierCarryParams) {a b N : ℕ}
    (ha : a < 2 ^ (P.j + 1)) (hb : b < 2 ^ (P.d - P.j)) (hN : N < 2 ^ P.d) (hmul : a * b = N) :
    P.fcCarrySeq a b P.L = 0 ∧
    ∀ ell < P.L,
      P.natLinConv a b ell + P.fcCarrySeq a b ell =
        limbVal P.k N ell + 2 ^ P.k * P.fcCarrySeq a b (ell + 1) := by
  have haL : a < 2 ^ (P.La * P.k) :=
    lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) P.j_lt_La_mul_k)
  have hbL : b < 2 ^ (P.Lb * P.k) :=
    lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) P.d_sub_j_le_Lb_mul_k)
  have hNL : N < 2 ^ (P.L * P.k) :=
    lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) P.hLk)
  have hsum_ab : ∑ ell ∈ Finset.range P.L, P.natLinConv a b ell * 2 ^ (ell * P.k) = N := by
    unfold natLinConv
    rw [P.sum_natLinConvOf_eq_mul, sum_limbVal_eq P.k P.La a haL, sum_limbVal_eq P.k P.Lb b hbL,
      hmul]
  have hinv := P.fcCarrySeq_invariant a b P.L
  rw [hsum_ab] at hinv
  have hKlast : P.fcCarrySeq a b P.L = 0 := by
    by_contra hne
    have hge : 1 ≤ P.fcCarrySeq a b P.L := Nat.pos_of_ne_zero hne
    have hbig : 2 ^ (P.L * P.k) ≤ P.fcCarrySeq a b P.L * 2 ^ (P.L * P.k) :=
      Nat.le_mul_of_pos_left _ hge
    omega
  rw [hKlast, zero_mul, add_zero] at hinv
  -- Digit uniqueness in base `2^k`: `(natLinConv + carry) % 2^k = limbVal k N ell`
  have hdigits : ∀ ell < P.L,
      (P.natLinConv a b ell + P.fcCarrySeq a b ell) % 2 ^ P.k = limbVal P.k N ell := by
    have hunique : ∀ (n : ℕ) (f g : ℕ → ℕ),
        (∀ i < n, f i < 2 ^ P.k) → (∀ i < n, g i < 2 ^ P.k) →
        ∑ i ∈ Finset.range n, f i * 2 ^ (i * P.k) = ∑ i ∈ Finset.range n, g i * 2 ^ (i * P.k) →
        ∀ i < n, f i = g i := by
      intro n
      induction n with
      | zero => intro _ _ _ _ _ i hi; omega
      | succ n ih =>
        intro f g hf hg hsum
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
        simp only [zero_mul, pow_zero, mul_one] at hsum
        have hfac : ∀ h : ℕ → ℕ,
            ∑ x ∈ Finset.range n, h (x + 1) * 2 ^ ((x + 1) * P.k) =
              (∑ x ∈ Finset.range n, h (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k := by
          intro h
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => by
            rw [show (x + 1) * P.k = x * P.k + P.k by ring, pow_add]; ring)
        rw [hfac f, hfac g] at hsum
        have hf0 := hf 0 (by omega)
        have hg0 := hg 0 (by omega)
        have h0 : f 0 = g 0 := by
          have hm1 : ((∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + f 0) % 2 ^ P.k =
            f 0 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf0]
          have hm2 : ((∑ x ∈ Finset.range n, g (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + g 0) % 2 ^ P.k =
            g 0 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg0]
          rw [← hm1, hsum, hm2]
        have hrest : ∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k) =
            ∑ x ∈ Finset.range n, g (x + 1) * 2 ^ (x * P.k) := by
          have h2k : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
          have hmul_eq : (∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k =
              (∑ x ∈ Finset.range n, g (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k := by omega
          exact Nat.eq_of_mul_eq_mul_right h2k hmul_eq
        have hih := ih (fun x => f (x + 1)) (fun x => g (x + 1))
          (fun x hx => hf (x + 1) (by omega)) (fun x hx => hg (x + 1) (by omega)) hrest
        intro i hi
        cases i with
        | zero => exact h0
        | succ i => exact hih i (by omega)
    exact hunique P.L
      (fun ell => (P.natLinConv a b ell + P.fcCarrySeq a b ell) % 2 ^ P.k)
      (limbVal P.k N)
      (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos P.k))
      (fun _ _ => limbVal_lt P.k N _)
      (by rw [← hinv, sum_limbVal_eq P.k P.L N hNL])
  refine ⟨hKlast, fun ell hell => ?_⟩
  rw [← hdigits ell hell]
  have hdef :
      P.fcCarrySeq a b (ell + 1) = (P.natLinConv a b ell + P.fcCarrySeq a b ell) / 2 ^ P.k :=
    rfl
  rw [hdef]
  have := Nat.div_add_mod (P.natLinConv a b ell + P.fcCarrySeq a b ell) (2 ^ P.k)
  linarith

/-- **Zero-Wrap Converse Theorem (`fourierCarry_imp_exact_mul`):**
If limb vectors `aL, bL, KL : Fin L -> N` satisfy the tight local bounds AND the Fourier-Carry
equation `aHat * bHat = NHat + (2^k - omega^r) * KHat` in `ZMod (2^m + 1)` at EVERY frequency `r`,
then ZERO modular wrap occurs, `a * b =
  N` EXACTLY in `ℕ`, and `KL` equals `fcCarrySeq a b (ell + 1)`! -/
theorem fourierCarry_imp_exact_mul (P : FourierCarryParams) (N : ℕ) (hN : N < 2 ^ P.d)
    (aL bL KL : Fin P.L → ℕ)
    (ha0 : ∀ ell : Fin P.L, P.La ≤ ell.val → aL ell = 0)
    (ha_lt : ∀ ell : Fin P.L, aL ell < 2 ^ P.k)
    (hb0 : ∀ ell : Fin P.L, P.Lb ≤ ell.val → bL ell = 0)
    (hb_lt : ∀ ell : Fin P.L, bL ell < 2 ^ P.k)
    (hKlast : KL ⟨P.L - 1, by have := P.L_pos; omega⟩ = 0)
    (hK_lt : ∀ ell : Fin P.L, KL ell < P.bCarry)
    (hFC : ∀ r : Fin P.L,
      dft P.L P.ω (fun ell => (aL ell : ZMod P.mod)) r *
      dft P.L P.ω (fun ell => (bL ell : ZMod P.mod)) r =
        dft P.L P.ω (P.limbVec N) r +
        ((2 : ZMod P.mod) ^ P.k - P.ω ^ r.val) *
          dft P.L P.ω (fun ell => (KL ell : ZMod P.mod)) r) :
    let a := ∑ p ∈ Finset.range P.La, (if hp : p < P.L then aL ⟨p, hp⟩ else 0) * 2 ^ (p * P.k)
    let b := ∑ q ∈ Finset.range P.Lb, (if hq : q < P.L then bL ⟨q, hq⟩ else 0) * 2 ^ (q * P.k)
    a * b = N ∧
    (∀ ell : Fin P.L, aL ell = limbVal P.k a ell.val) ∧
    (∀ ell : Fin P.L, bL ell = limbVal P.k b ell.val) ∧
    (∀ ell : Fin P.L, KL ell = P.fcCarrySeq a b (ell.val + 1)) := by
  intro a b
  let aF : ℕ → ℕ := fun p => if hp : p < P.L then aL ⟨p, hp⟩ else 0
  let bF : ℕ → ℕ := fun q => if hq : q < P.L then bL ⟨q, hq⟩ else 0
  let Kprev (ell : Fin P.L) : ℕ := KL ⟨(ell.val + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩
  -- Step 1: Invert the Fourier-Carry equation via `lInv * IDFT` to obtain modular equality at every
  -- `ell`.
  have hmod_eq : ∀ ell : Fin P.L,
      ((P.natLinConvOf aF bF ell.val + Kprev ell : ℕ) : ZMod P.mod) =
        ((limbVal P.k N ell.val + 2 ^ P.k * KL ell : ℕ) : ZMod P.mod) := by
    intro ell
    let lhsF : Fin P.L → ZMod P.mod :=
      fun e => cyclicConv P.L (fun p => (aL p : ZMod P.mod)) (fun q => (bL q : ZMod P.mod)) e +
        P.shiftRight (fun e' => (KL e' : ZMod P.mod)) e
    let rhsF : Fin P.L → ZMod P.mod :=
      fun e => P.limbVec N e + (2 : ZMod P.mod) ^ P.k * (KL e : ZMod P.mod)
    have hdft_eq : dft P.L P.ω lhsF = dft P.L P.ω rhsF := by
      funext r
      have h1 : dft P.L P.ω lhsF r =
          dft P.L P.ω
            (cyclicConv P.L (fun p => (aL p : ZMod P.mod)) (fun q => (bL q : ZMod P.mod))) r +
          dft P.L P.ω (P.shiftRight (fun e' => (KL e' : ZMod P.mod))) r := by
        unfold lhsF dft; simp_rw [add_mul]; exact Finset.sum_add_distrib
      have h2 : dft P.L P.ω rhsF r =
          dft P.L P.ω (P.limbVec N) r +
          (2 : ZMod P.mod) ^ P.k * dft P.L P.ω (fun e' => (KL e' : ZMod P.mod)) r := by
        unfold rhsF dft; simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2, P.dft_cyclicConv, P.dft_shiftRight, hFC r]
      ring
    have heval : lhsF ell = rhsF ell := by
      rw [← P.idft_dft lhsF ell, hdft_eq, P.idft_dft rhsF ell]
    have hlhs : lhsF ell = ((P.natLinConvOf aF bF ell.val + Kprev ell : ℕ) : ZMod P.mod) := by
      unfold lhsF shiftRight Kprev
      rw [P.cyclicConv_eq_natLinConvOf aL bL ha0 hb0 ell]
      push_cast; rfl
    have hrhs : rhsF ell = ((limbVal P.k N ell.val + 2 ^ P.k * KL ell : ℕ) : ZMod P.mod) := by
      unfold rhsF limbVec; push_cast; rfl
    rw [← hlhs, ← hrhs, heval]
  -- Step 2: Zero modular wrap! Both sides are strictly `< P.mod = 2^m + 1`, so equality holds in
  -- `ℕ`!
  have hnat_eq : ∀ ell : Fin P.L,
      P.natLinConvOf aF bF ell.val + Kprev ell = limbVal P.k N ell.val + 2 ^ P.k * KL ell := by
    intro ell
    have hconv_le : P.natLinConvOf aF bF ell.val ≤ min P.La P.Lb * (2 ^ P.k - 1) ^ 2 := by
      refine P.natLinConvOf_le ?_ ?_ ell.val
      · intro p hp; simp only [aF, lt_of_lt_of_le hp P.La_le_L, ↓reduceDIte]; exact ha_lt _
      · intro q hq; simp only [bF, lt_of_lt_of_le hq P.Lb_le_L, ↓reduceDIte]; exact hb_lt _
    have hKprev_lt : Kprev ell < P.bCarry := hK_lt _
    have hK_lt' : KL ell < P.bCarry := hK_lt ell
    have hN_lt : limbVal P.k N ell.val < 2 ^ P.k := limbVal_lt P.k N ell.val
    have hm := P.hm_bound
    change min P.La P.Lb * 2 ^ (2 * P.k) ≤ 2 ^ P.m at hm
    have h2k_sq : 2 ^ (2 * P.k) = 2 ^ P.k * 2 ^ P.k := by rw [two_mul, pow_add]
    have hlhs_lt : P.natLinConvOf aF bF ell.val + Kprev ell < P.mod := by
      unfold bCarry at hKprev_lt
      unfold mod
      have hsq : (2 ^ P.k - 1) ^ 2 + 2 ^ P.k ≤ 2 ^ P.k * 2 ^ P.k := by
        zify [show 1 ≤ 2 ^ P.k by omega]
        have : 2 ≤ (2 : ℤ) ^ P.k := by
          exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) P.hk)
        nlinarith
      calc P.natLinConvOf aF bF ell.val + Kprev ell
          < min P.La P.Lb * (2 ^ P.k - 1) ^ 2 + min P.La P.Lb * 2 ^ P.k := by omega
        _ = min P.La P.Lb * ((2 ^ P.k - 1) ^ 2 + 2 ^ P.k) := by ring
        _ ≤ min P.La P.Lb * (2 ^ P.k * 2 ^ P.k) := Nat.mul_le_mul_left _ hsq
        _ = min P.La P.Lb * 2 ^ (2 * P.k) := by rw [h2k_sq]
        _ ≤ 2 ^ P.m := hm
        _ < 2 ^ P.m + 1 := Nat.lt_succ_self _
    have hrhs_lt : limbVal P.k N ell.val + 2 ^ P.k * KL ell < P.mod := by
      unfold bCarry at hK_lt'
      unfold mod
      have h1 : KL ell + 1 ≤ min P.La P.Lb * 2 ^ P.k := hK_lt'
      have h2 : 2 ^ P.k * KL ell + 2 ^ P.k ≤ min P.La P.Lb * 2 ^ (2 * P.k) := by
        rw [h2k_sq]
        calc 2 ^ P.k * KL ell + 2 ^ P.k = 2 ^ P.k * (KL ell + 1) := by ring
          _ ≤ 2 ^ P.k * (min P.La P.Lb * 2 ^ P.k) := Nat.mul_le_mul_left _ h1
          _ = min P.La P.Lb * (2 ^ P.k * 2 ^ P.k) := by ring
      omega
    have hval := congrArg ZMod.val (hmod_eq ell)
    rw [ZMod.val_natCast_of_lt hlhs_lt, ZMod.val_natCast_of_lt hrhs_lt] at hval
    exact hval
  -- Step 3: Telescope weighted sum to prove `a * b = N`!
  have hab_eq : a * b = N := by
    have hKprev0 : Kprev ⟨0, P.L_pos⟩ = 0 := by
      unfold Kprev
      have hidx : (⟨(0 + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩ : Fin P.L) =
          ⟨P.L - 1, by have := P.L_pos; omega⟩ := by
        ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by have := P.L_pos; omega)]
      rw [hidx]; exact hKlast
    have hKprev_succ : ∀ n : ℕ, ∀ hn : n + 1 < P.L,
        Kprev ⟨n + 1, hn⟩ = KL ⟨n, by omega⟩ := by
      intro n hn
      unfold Kprev
      congr 1; ext; dsimp only
      rw [show n + 1 + P.L - 1 = n + P.L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsum_eq :
        ∑ ell ∈ Finset.range P.L, P.natLinConvOf aF bF ell * 2 ^ (ell * P.k) +
          ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then Kprev ⟨ell,
            h⟩ else 0) * 2 ^ (ell * P.k) =
        ∑ ell ∈ Finset.range P.L, limbVal P.k N ell * 2 ^ (ell * P.k) +
          ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then 2 ^ P.k * KL ⟨ell,
            h⟩ else 0) * 2 ^ (ell * P.k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ell hell => ?_)
      rw [Finset.mem_range] at hell
      simp only [hell, ↓reduceDIte, ← add_mul]
      rw [hnat_eq ⟨ell, hell⟩]
    have htelesc :
        ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then Kprev ⟨ell, h⟩ else 0) * 2 ^ (ell * P.k) =
        ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then 2 ^ P.k * KL ⟨ell,
          h⟩ else 0) * 2 ^ (ell * P.k) := by
      have hrange : Finset.range P.L = Finset.range ((P.L - 1) + 1) := by
        congr 1; have := P.L_pos; omega
      conv_lhs => rw [hrange, Finset.sum_range_succ']
      conv_rhs => rw [hrange, Finset.sum_range_succ]
      simp only [P.L_pos, ↓reduceDIte, hKprev0, zero_mul, add_zero]
      have hlast_zero : (if h : P.L - 1 < P.L then 2 ^ P.k * KL ⟨P.L - 1, h⟩ else 0) * 2 ^ ((P.L -
        1) * P.k) = 0 := by
        have hlt : P.L - 1 < P.L := by have := P.L_pos; omega
        simp only [hlt, ↓reduceDIte, hKlast, mul_zero, zero_mul]
      rw [hlast_zero, add_zero]
      refine Finset.sum_congr rfl (fun ell hell => ?_)
      rw [Finset.mem_range] at hell
      have h1 : ell + 1 < P.L := by omega
      have h2 : ell < P.L := by omega
      simp only [h1, h2, ↓reduceDIte, hKprev_succ ell h1, show (ell + 1) * P.k =
        ell * P.k + P.k by ring, pow_add]
      ring
    have hNL : N < 2 ^ (P.L * P.k) := lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) P.hLk)
    have h1 := P.sum_natLinConvOf_eq_mul aF bF
    have h2 := sum_limbVal_eq P.k P.L N hNL
    change ∑ ell ∈ Finset.range P.L, P.natLinConvOf aF bF ell * 2 ^ (ell * P.k) = a * b at h1
    omega
  -- Step 4: Recover `aL = limbVal k a` and `bL = limbVal k b` by base-`2^k` digit uniqueness.
  have hlimb_rec : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ P.k) →
      ∀ i < n, f i = limbVal P.k (∑ j ∈ Finset.range n, f j * 2 ^ (j * P.k)) i := by
    intro n
    induction n with
    | zero => intro _ _ i hi; omega
    | succ n ih =>
      intro f hf i hi
      rw [Finset.sum_range_succ']
      simp only [zero_mul, pow_zero, mul_one]
      have hfac : ∑ x ∈ Finset.range n, f (x + 1) * 2 ^ ((x + 1) * P.k) =
          (∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => by
          rw [show (x + 1) * P.k = x * P.k + P.k by ring, pow_add]; ring)
      rw [hfac]
      cases i with
      | zero =>
        unfold limbVal
        simp only [zero_mul, pow_zero, Nat.div_one]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hf 0 (by omega))]
      | succ i =>
        have hdiv : ((∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + f 0) / 2 ^ P.k =
            ∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k) := by
          rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos P.k), Nat.div_eq_of_lt (hf 0 (by omega)),
            add_zero]
        have hshift : limbVal P.k ((∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k +
          f 0) (i + 1) =
            limbVal P.k (∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) i := by
          unfold limbVal
          rw [show (i + 1) * P.k = P.k + i * P.k by ring, pow_add, ← Nat.div_div_eq_div_mul, hdiv]
        rw [hshift]
        exact ih (fun x => f (x + 1)) (fun x hx => hf (x + 1) (by omega)) i (by omega)
  have hsum_lt : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ P.k) →
      ∑ j ∈ Finset.range n, f j * 2 ^ (j * P.k) < 2 ^ (n * P.k) := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro f hf
      rw [Finset.sum_range_succ, show (n + 1) * P.k = n * P.k + P.k by ring, pow_add]
      have h1 := ih f (fun i hi => hf i (by omega))
      have h2 : f n + 1 ≤ 2 ^ P.k := hf n (by omega)
      have h3 : (f n + 1) * 2 ^ (n * P.k) ≤ 2 ^ P.k * 2 ^ (n * P.k) := Nat.mul_le_mul_right _ h2
      linarith
  have ha_rec : ∀ ell : Fin P.L, aL ell = limbVal P.k a ell.val := by
    intro ell
    by_cases hlt : ell.val < P.La
    · have h1 := hlimb_rec P.La aF (fun p hp => by
          simp only [aF, lt_of_lt_of_le hp P.La_le_L, ↓reduceDIte]; exact ha_lt _) ell.val hlt
      simpa only [aF, ell.isLt, ↓reduceDIte] using h1
    · rw [ha0 ell (not_lt.mp hlt)]
      symm
      apply limbVal_eq_zero_of_lt
      have ha_lt_pow : a < 2 ^ (P.La * P.k) :=
        hsum_lt P.La aF (fun p hp => by
          simp only [aF, lt_of_lt_of_le hp P.La_le_L, ↓reduceDIte]; exact ha_lt _)
      exact lt_of_lt_of_le ha_lt_pow
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right P.k (not_lt.mp hlt)))
  have hb_rec : ∀ ell : Fin P.L, bL ell = limbVal P.k b ell.val := by
    intro ell
    by_cases hlt : ell.val < P.Lb
    · have h1 := hlimb_rec P.Lb bF (fun q hq => by
          simp only [bF, lt_of_lt_of_le hq P.Lb_le_L, ↓reduceDIte]; exact hb_lt _) ell.val hlt
      simpa only [bF, ell.isLt, ↓reduceDIte] using h1
    · rw [hb0 ell (not_lt.mp hlt)]
      symm
      apply limbVal_eq_zero_of_lt
      have hb_lt_pow : b < 2 ^ (P.Lb * P.k) :=
        hsum_lt P.Lb bF (fun q hq => by
          simp only [bF, lt_of_lt_of_le hq P.Lb_le_L, ↓reduceDIte]; exact hb_lt _)
      exact lt_of_lt_of_le hb_lt_pow
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right P.k (not_lt.mp hlt)))
  -- Step 5: Carry uniqueness by induction on `ell`.
  have hconv_eq : ∀ ell : ℕ, P.natLinConvOf aF bF ell = P.natLinConv a b ell := by
    intro ell
    unfold natLinConv natLinConvOf
    refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => ?_))
    rw [Finset.mem_range] at hp hq
    have hpL : p < P.L := lt_of_lt_of_le hp P.La_le_L
    have hqL : q < P.L := lt_of_lt_of_le hq P.Lb_le_L
    simp only [aF, bF, hpL, hqL, ↓reduceDIte, ha_rec ⟨p, hpL⟩, hb_rec ⟨q, hqL⟩]
  have hK_rec : ∀ n : ℕ, ∀ hn : n < P.L, KL ⟨n, hn⟩ = P.fcCarrySeq a b (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have heq := hnat_eq ⟨0, hn⟩
      rw [hconv_eq 0] at heq
      have hK0 : Kprev ⟨0, hn⟩ = 0 := by
        unfold Kprev
        have hidx : (⟨(0 + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩ : Fin P.L) =
            ⟨P.L - 1, by have := P.L_pos; omega⟩ := by
          ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by have := P.L_pos; omega)]
        rw [hidx]; exact hKlast
      rw [hK0] at heq
      have hdef : P.fcCarrySeq a b 1 = (P.natLinConv a b 0 + 0) / 2 ^ P.k := rfl
      rw [hdef]
      have hltN : limbVal P.k N 0 < 2 ^ P.k := limbVal_lt P.k N 0
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos P.k), Nat.div_eq_of_lt hltN, zero_add]
    | succ n ih =>
      intro hn
      have heq := hnat_eq ⟨n + 1, hn⟩
      rw [hconv_eq (n + 1)] at heq
      have hKp : Kprev ⟨n + 1, hn⟩ = KL ⟨n, by omega⟩ := by
        unfold Kprev
        congr 1; ext; dsimp only
        rw [show n + 1 + P.L - 1 = n + P.L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hKp, ih (by omega)] at heq
      have hdef : P.fcCarrySeq a b (n + 2) =
        (P.natLinConv a b (n + 1) + P.fcCarrySeq a b (n + 1)) / 2 ^ P.k := rfl
      rw [hdef]
      have hltN : limbVal P.k N (n + 1) < 2 ^ P.k := limbVal_lt P.k N (n + 1)
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos P.k), Nat.div_eq_of_lt hltN, zero_add]
  exact ⟨hab_eq, ha_rec, hb_rec, fun ell => hK_rec ell.val ell.isLt⟩

end FourierCarryParams

/-! ### 4. Pure 2-Layer Complete Bipartite Graph (`FCVertex`, `FCEdge`, `fourierCarryBTN`) -/

/-- The 3 parallel Fourier streams carried between Layer 0 (`Fwd1`) and Layer 1 (`M_t`). -/
inductive FCStream where
  | A | B | K
  deriving DecidableEq

/-- Equivalence between the three Fourier-Carry streams and `Fin 3`. -/
def fcStreamEquiv : FCStream ≃ Fin 3 where
  toFun | .A => 0 | .B => 1 | .K => 2
  invFun | ⟨0, _⟩ => .A | ⟨1, _⟩ => .B | ⟨2, _⟩ => .K
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype FCStream := Fintype.ofEquiv (Fin 3) fcStreamEquiv.symm

lemma card_FCStream : Fintype.card FCStream = 3 := by
  rw [Fintype.card_congr fcStreamEquiv, Fintype.card_fin]

/-- Pure 2-layer vertex set: `3 * L2` Color-0 `Fwd1` vertices and `L1` Color-1 `Merged` vertices. -/
inductive FCVertex (P : FourierCarryParams) where
  | fwd1 (st : FCStream) (i : Fin P.L2)
  | merged (t : Fin P.L1)
  deriving DecidableEq

/-- Explicit finiteness equivalence for `FCVertex`. -/
def fcVertexEquiv (P : FourierCarryParams) :
    FCVertex P ≃ (FCStream × Fin P.L2) ⊕ Fin P.L1 where
  toFun
    | .fwd1 st i => Sum.inl (st, i)
    | .merged t => Sum.inr t
  invFun
    | Sum.inl (st, i) => .fwd1 st i
    | Sum.inr t => .merged t
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨st, i⟩ | t <;> rfl

instance (P : FourierCarryParams) : Fintype (FCVertex P) :=
  Fintype.ofEquiv _ (fcVertexEquiv P).symm

/-- Bit-edges of the pure 2-layer Fourier-Carry BTN: `3 * L2 * L1 * w = 3 * L * w` edges! -/
structure FCEdge (P : FourierCarryParams) where
  /-- Stream tag (`A`, `B`, or `K`). -/
  st : FCStream
  /-- Stage-1 row index `i : Fin L2`. -/
  i : Fin P.L2
  /-- Stage-1 column / merged vertex index `t : Fin L1`. -/
  t : Fin P.L1
  /-- Bit index `b : Fin w` inside the `w`-bit modular wire. -/
  b : Fin P.w
  deriving DecidableEq

/-- Explicit finiteness equivalence for `FCEdge`. -/
def fcEdgeEquiv (P : FourierCarryParams) :
    FCEdge P ≃ FCStream × Fin P.L2 × Fin P.L1 × Fin P.w where
  toFun e := (e.st, e.i, e.t, e.b)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨st, i, t, b⟩; rfl

instance (P : FourierCarryParams) : Fintype (FCEdge P) :=
  Fintype.ofEquiv _ (fcEdgeEquiv P).symm

/-- Color-0 endpoint `Fwd1(st, i)` of a Fourier-Carry edge. -/
@[expose] def fcSrc (P : FourierCarryParams) (e : FCEdge P) : FCVertex P := .fwd1 e.st e.i
/-- Color-1 endpoint `Merged(t)` of a Fourier-Carry edge. -/
@[expose] def fcDst (P : FourierCarryParams) (e : FCEdge P) : FCVertex P := .merged e.t

/-- Proper 2-coloring of Fourier-Carry BTN vertices. -/
def fcColor (P : FourierCarryParams) : FCVertex P → Bool
  | .fwd1 _ _ => false
  | .merged _ => true

lemma fc_color_ne (P : FourierCarryParams) (e : FCEdge P) :
    fcColor P (fcSrc P e) ≠ fcColor P (fcDst P e) := by
  simp [fcColor, fcSrc, fcDst]

lemma card_FCEdge (P : FourierCarryParams) :
    Fintype.card (FCEdge P) = 3 * P.L * P.w := by
  rw [Fintype.card_congr (fcEdgeEquiv P)]
  simp only [Fintype.card_prod, card_FCStream, Fintype.card_fin]
  calc 3 * (P.L2 * (P.L1 * P.w)) = 3 * (P.L2 * P.L1) * P.w := by ring
    _ = 3 * P.L * P.w := by rw [P.L2_mul_L1]

lemma card_incident_fwd1 (P : FourierCarryParams) (st : FCStream) (i : Fin P.L2) :
    (incidentSet (fcSrc P) (fcDst P) (.fwd1 st i)).card = P.L1 * P.w := by
  have heq : incidentSet (fcSrc P) (fcDst P) (.fwd1 st i) =
      (Finset.univ : Finset (Fin P.L1 × Fin P.w)).image (fun p => ⟨st, i, p.1, p.2⟩) := by
    ext e
    simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst,
      reduceCtorEq, or_false, Finset.mem_image, FCVertex.fwd1.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨(e.t, e.b), rfl⟩
    · rintro ⟨⟨t, b⟩, rfl⟩; exact ⟨rfl, rfl⟩
  rw [heq, Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
  · rintro ⟨t1, b1⟩ ⟨t2, b2⟩ h; cases h; rfl

lemma card_incident_merged (P : FourierCarryParams) (t : Fin P.L1) :
    (incidentSet (fcSrc P) (fcDst P) (.merged t)).card = 3 * P.L2 * P.w := by
  have heq : incidentSet (fcSrc P) (fcDst P) (.merged t) =
      (Finset.univ : Finset (FCStream × Fin P.L2 × Fin P.w)).image (fun p => ⟨p.1, p.2.1, t,
        p.2.2⟩) := by
    ext e
    simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst,
      reduceCtorEq, false_or, Finset.mem_image, FCVertex.merged.injEq]
    constructor
    · intro h; subst h; exact ⟨(e.st, e.i, e.b), rfl⟩
    · rintro ⟨⟨st, i, b⟩, rfl⟩; rfl
  rw [heq, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, card_FCStream]; ring
  · rintro ⟨s1, i1, b1⟩ ⟨s2, i2, b2⟩ h; cases h; rfl

/-- Exact parallel-edge multiplicity between ANY two vertices is at most `P.w`! -/
theorem fc_parallelEdgeCount_le (P : FourierCarryParams) (u v : FCVertex P) :
    (Finset.univ.filter (fun e : FCEdge P =>
      (fcSrc P e = u ∧ fcDst P e = v) ∨ (fcSrc P e = v ∧ fcDst P e = u))).card ≤ P.w := by
  cases u with
  | fwd1 st i =>
    cases v with
    | fwd1 st2 i2 =>
      have : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .fwd1 st i ∧ fcDst P e = .fwd1 st2 i2) ∨
          (fcSrc P e = .fwd1 st2 i2 ∧ fcDst P e = .fwd1 st i)) = ∅ := by
        ext e; simp [fcSrc, fcDst]
      simp [this]
    | merged t =>
      have heq : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .fwd1 st i ∧ fcDst P e = .merged t) ∨
          (fcSrc P e = .merged t ∧ fcDst P e = .fwd1 st i)) =
          (Finset.univ : Finset (Fin P.w)).image (fun b => ⟨st, i, t, b⟩) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst, reduceCtorEq,
          false_and, or_false, Finset.mem_image, FCVertex.fwd1.injEq, FCVertex.merged.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨e.b, rfl⟩
        · rintro ⟨b, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro b1 b2 h; cases h; rfl
  | merged t =>
    cases v with
    | merged t2 =>
      have : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .merged t ∧ fcDst P e = .merged t2) ∨
          (fcSrc P e = .merged t2 ∧ fcDst P e = .merged t)) = ∅ := by
        ext e; simp [fcSrc, fcDst]
      simp [this]
    | fwd1 st i =>
      have heq : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .merged t ∧ fcDst P e = .fwd1 st i) ∨
          (fcSrc P e = .fwd1 st i ∧ fcDst P e = .merged t)) =
          (Finset.univ : Finset (Fin P.w)).image (fun b => ⟨st, i, t, b⟩) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst, reduceCtorEq,
          false_and, false_or, Finset.mem_image, FCVertex.fwd1.injEq, FCVertex.merged.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨e.b, rfl⟩
        · rintro ⟨b, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro b1 b2 h; cases h; rfl


end Papers.unconditional_subexp_factoring.FourierCarryBTN
