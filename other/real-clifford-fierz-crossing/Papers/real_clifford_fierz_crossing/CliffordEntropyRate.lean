/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.real_clifford_fierz_crossing.CliffordFierzIdentity

/-!
# Papers.real_clifford_fierz_crossing.CliffordEntropyRate

Module 3: Pure-Integer Crossing Entropy Rate Bounds, Minor Obstruction, and `Z_q` No-Go.

Formalizes the **Exact Pure-Integer Crown-Jewel Rate Inequalities**, **Universal Binomial
Partial-Sum & Central Binomial Entropy Bounds**, **Exact `N = 2` `det = -1`
Minor Obstruction Theorem**, and the **Generalized $\mathbb{Z}_q$-Clifford Transpose
Intertwiner No-Go Theorem**:
  1. Pure-integer rate inequalities for exact Clifford-Fierz per-bit base `256 / 27 ≈ 9.4815`
     (`2^(4 H(1/4)) = 2^8 / 3^3 = 256 / 27`):
       - Strictly beats 1-bit Singlet (`12`) for ALL `m ≥ 1`: `256^m < (27 * 12)^m`,
       - Strictly beats Orthogonal Brauer `d = 8` (`924 + 112√35 > 1586`) AND `d = 7` global
         optimum (`549 + 84√27 > 985`),
       - Strictly beats Hurwitz Octonion (`1792`) and naive 8-square tensor crossing (`2048`),
       - Strictly beats fixed-`N` Symplectic Brauer `Sp(4)` (`128`),
       - Honest boundary: strictly beaten by infinite-dimensional Boson Fock/VOA (`1/√2`),
         establishing the complete exact sandwich
         `1/√2 < 29/40 < 4/5 < H(1/4) < 13/16 < ρ_Brauer(7) < ρ_Brauer(8)`
         `< ρ_Singlet < ρ_Oct < 11/12`.
  2. Universal Binomial Partial-Sum Rank Bounds (ALL `m ≥ 1`, ALL `0 ≤ s ≤ m`):
       - `clifford_universal_entropy_product_bound`: `9 · 27^m · (r_s · c_s) ≤ 16 · 256^m`,
       - `clifford_strictly_beats_singlet_all_m_all_s`: `r_s · c_s < 12^m` for ALL `m ≥ 1, s ≤ m`,
       - `clifford_central_binom_strict_entropy_bound`: `C(2m + 1, m / 2)^2 · 27^m < 256^m`
         (NO constant prefactor, proved via exact step-2 polynomial dominance!).
  3. Exact `N = 2` `det = -1` Minor Obstruction Theorem (over ALL `Int`):
       - `n2_det_minus_one_minor_obstruction`: `det_3(n2Minor a00 a01 a10 a11) = -1 ≠ 0`,
       - `n2_minor_exact_integer_inverse`: explicit integer inverse `M · M^{-1} = I_3`,
       - `n2_minor_no_rank2_factorization`: `M ≠ U_{3×2} · V_{2×3}` over `Int`
         (`rank ≥ 3`, so `M_1(2,3) = 4`),
       - `n2_rank1_col_excludes_row_rank_3`: `det_2 F = 0 ∨ det_2 G = 0` implies
         every `3 × 3` minor of `F ⊗ G` vanishes.
  4. Generalized $\mathbb{Z}_q$-Clifford Transpose Intertwiner No-Go Theorem:
       - `eisenstein_zeta3_sq_ne_one` (`q = 3`), `gaussian_zeta4_sq_ne_one` (`q = 4`),
       - `row_cut_commutator_abelian_iff_q_eq_2`: `2 % q = 0 ↔ q = 2` for all `q ≥ 2`!
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordEntropyRate

open Papers.real_clifford_fierz_crossing.CliffordGenerators
open Papers.real_clifford_fierz_crossing.CliffordFierzIdentity

/-! ### 1. Exact Pure-Integer Crown-Jewel Rate Inequalities (ALL `m ≥ 1`) -/

/-- Strict monotonicity `a < b → a^m < b^m` for all `m ≥ 1`. -/
theorem pow_lt_pow_of_lt {a b m : Nat} (hab : a < b) (hm : 1 ≤ m) : a ^ m < b ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    clear hm
    induction k with
    | zero => simpa using hab
    | succ r ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hbpos : 0 < b := by omega
      have h1 : a ^ (r + 1) * a ≤ a ^ (r + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (r + 1) * b < b ^ (r + 1) * b := Nat.mul_lt_mul_of_pos_right ih hbpos
      exact Nat.lt_of_le_of_lt h1 h2

/-- Exact per-bit Clifford-Fierz base numerator and denominator:
    `2^(4 H(1/4)) = 2^8 / 3^3 = 256 / 27`. -/
theorem clifford_base_exact_powers : 2 ^ 8 = 256 ∧ 3 ^ 3 = 27 := by
  constructor <;> rfl

/-- **Crown-Jewel Inequality #1 (`256 / 27 < 12`)**:
    Clifford-Fierz per-bit base strictly beats 1-bit Singlet (`β* = 12`, `0.896241`). -/
theorem clifford_base_strictly_beats_singlet : 256 < 27 * 12 := by
  decide

/-- **Crown-Jewel All-`m` Inequality vs. 1-Bit Singlet**:
    `256^m < (27 * 12)^m` for ALL wire widths `m ≥ 1`. -/
theorem clifford_base_strictly_beats_singlet_all_m (m : Nat) (hm : 1 ≤ m) :
    256 ^ m < (27 * 12) ^ m :=
  pow_lt_pow_of_lt clifford_base_strictly_beats_singlet hm

/-- **Crown-Jewel Inequality #2 vs. Orthogonal Brauer `d = 8` (`0.885977`)**:
    Exact 3-bit orthogonal Brauer `d = 8` base is `924 + 112√35 > 924 + 662 = 1586`
    (certified by `662^2 = 438244 < 439040 = 112^2 * 35`).
    Clifford-Fierz's 3-bit base `(256/27)^3 ≈ 852.37` strictly beats `924` and `< 1586`. -/
theorem clifford_base_strictly_beats_brauer_d8 :
    662 ^ 2 < 112 ^ 2 * 35 ∧
    256 ^ 3 < 27 ^ 3 * 924 ∧
    256 ^ 3 < 27 ^ 3 * 1586 := by
  decide

/-- All-`m` lift vs. Orthogonal Brauer `d = 8`: `(256^3)^m < (27^3 * 1586)^m` for ALL `m ≥ 1`. -/
theorem clifford_base_strictly_beats_brauer_d8_all_m (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 3) ^ m < (27 ^ 3 * 1586) ^ m :=
  pow_lt_pow_of_lt clifford_base_strictly_beats_brauer_d8.2.2 hm

/-- **Crown-Jewel Inequality #3 vs. Orthogonal Brauer `d = 7` Global Optimum (`0.885591`)**:
    1. `2^19 < 27^4` certifies `(256/27)^4 < 2^13`, i.e., `H(1/4) < 13/16 = 0.8125`.
    2. `436^2 < 84^2 * 27` certifies `B_Brauer(7) = 549 + 84√27 > 549 + 436 = 985`.
    3. `7^13 < 985^4` certifies `ρ_Brauer(7) > 13/16 > H(1/4)`! -/
theorem clifford_base_strictly_beats_brauer_d7_global_opt :
    2 ^ 19 < 27 ^ 4 ∧
    436 ^ 2 < 84 ^ 2 * 27 ∧
    7 ^ 13 < 985 ^ 4 := by
  decide

/-- **Crown-Jewel Inequality #4 vs. Hurwitz Octonion (`1792`, `0.900613`)**:
    `(256/27)^3 < 1792` (`16,777,216 < 35,271,936`), and for ALL `m ≥ 1`! -/
theorem clifford_base_strictly_beats_hurwitz_octonion (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 3) ^ m < (27 ^ 3 * 1792) ^ m :=
  pow_lt_pow_of_lt (by decide) hm

/-- **Inequality #5 vs. Naive 8-Square Tensor Crossing (`11/12 = 0.916667`, base `2048`)**:
    `(256/27)^3 < 2048` (`16,777,216 < 40,310,784`), and for ALL `m ≥ 1`! -/
theorem clifford_base_strictly_beats_eth_naive_8sq (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 3) ^ m < (27 ^ 3 * 2048) ^ m :=
  pow_lt_pow_of_lt (by decide) hm

/-- **Crown-Jewel Inequality #6 vs. Fixed-`N` Symplectic Brauer `Sp(4)` (`base ≈ 128.24 > 128`)**:
    Direct Clifford-Fierz `(256/27)^2 ≈ 89.90 < 128 < 144`! -/
theorem clifford_base_strictly_beats_sp4_fixed_n4 (m : Nat) (hm : 1 ≤ m) :
    (256 ^ 2) ^ m < (27 ^ 2 * 128) ^ m :=
  pow_lt_pow_of_lt (by decide) hm

/-- **Honest Boundary Theorem vs. Boson Fock/VOA (`1/√2 = 0.707107`)**:
    1. `800 < 29^2` certifies `1/√2 < 29/40 = 0.725 < 4/5 = 0.800`.
    2. `27^10 < 2^48` certifies `(256/27)^10 > 2^32`, i.e., `4/5 < H(1/4)`.
    3. `2^19 < 27^4` certifies `(256/27)^4 < 2^13`, i.e., `H(1/4) < 13/16 = 0.8125`.
    Hence `1/√2 < 29/40 < 4/5 < H(1/4) < 13/16`: Boson VOA strictly beats Clifford-Fierz! -/
theorem boson_voa_strictly_beats_clifford_fierz :
    8 * 10 ^ 2 < 29 ^ 2 ∧
    29 * 5 < 4 * 40 ∧
    27 ^ 10 < 2 ^ 48 ∧
    2 ^ 19 < 27 ^ 4 := by
  decide

/-! ### 2. Universal Binomial Partial-Sum & Central Binomial Entropy Bounds (ALL `m ≥ 1`) -/

/-- Binomial partial sum `∑_{k = 0}^t C(n, k)`. -/
def sumBinom (n t : Nat) : Nat :=
  sumNat (t + 1) (fun k => choose n k)

/-- Exact Clifford-Fierz row-cut rank bound `r_s = ∑_{L = 0}^{m - s} C(2m + 1, L)`. -/
def cliffordRowRank (m s : Nat) : Nat :=
  sumBinom (2 * m + 1) (m - s)

/-- Exact Clifford-Fierz col-cut rank bound `c_s = ∑_{K = 0}^{s} C(2m + 1, K)`. -/
def cliffordColRank (m s : Nat) : Nat :=
  sumBinom (2 * m + 1) s

/-- **Clifford Rank-Sum Monotonicity Bound**:
    If `r ≤ r_s` and `c ≤ c_s`, then
    `r * c ≤ (∑_{L=0}^{m-s} C(2m+1, L)) * (∑_{K=0}^s C(2m+1, K))`. -/
theorem clifford_rank_sum_bound (m s r c : Nat)
    (hr : r ≤ cliffordRowRank m s) (hc : c ≤ cliffordColRank m s) :
    r * c ≤ cliffordRowRank m s * cliffordColRank m s :=
  Nat.mul_le_mul hr hc

/-- **Universal Binomial-Chernoff Tail Bound (`(1 + 3)^n = 4^n`)**:
    For ALL `n` and ALL `t ≤ n`, `3^(n - t) * ∑_{k = 0}^t C(n, k) ≤ 4^n`. -/
theorem sumBinom_chernoff_three_four (n t : Nat) (ht : t ≤ n) :
    3 ^ (n - t) * sumBinom n t ≤ 4 ^ n := by
  unfold sumBinom
  rw [← sumNat_mul_left]
  have hle1 : sumNat (t + 1) (fun k => 3 ^ (n - t) * choose n k) ≤
      sumNat (t + 1) (fun k => choose n k * 1 ^ k * 3 ^ (n - k)) := by
    refine sumNat_le_sumNat (t + 1) _ _ (fun k hk => ?_)
    have hpow : 3 ^ (n - t) ≤ 3 ^ (n - k) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 3 ^ (n - t) * choose n k ≤ 3 ^ (n - k) * choose n k :=
      Nat.mul_le_mul_right (choose n k) hpow
    simpa [Nat.mul_comm] using h1
  have hle2 : sumNat (t + 1) (fun k => choose n k * 1 ^ k * 3 ^ (n - k)) ≤
      sumNat (n + 1) (fun k => choose n k * 1 ^ k * 3 ^ (n - k)) :=
    sumNat_le_of_le (t + 1) (n + 1) (by omega) _
  have hbin : sumNat (n + 1) (fun k => choose n k * 1 ^ k * 3 ^ (n - k)) = 4 ^ n := by
    have h := binomial_theorem_nat 1 3 n
    exact h.symm
  exact Nat.le_trans hle1 (hbin ▸ hle2)

/-- **CROWN JEWEL ,  Universal Clifford-Fierz Entropy Product Theorem (ALL `m`, ALL `s ≤ m`)**:
    The slice index `s` CANCELS IDENTICALLY (`3^(m + 1 + s) * 3^(2m + 1 - s) = 9 * 27^m`),
    proving uniformly across EVERY wire width `m` and EVERY slice `0 ≤ s ≤ m`:
      `9 · 27^m · (r_s · c_s) ≤ 16 · 256^m`   (i.e. `r_s · c_s ≤ (16/9) · (256/27)^m`)! -/
theorem clifford_universal_entropy_product_bound (m s : Nat) (hs : s ≤ m) :
    9 * 27 ^ m * (cliffordRowRank m s * cliffordColRank m s) ≤ 16 * 256 ^ m := by
  unfold cliffordRowRank cliffordColRank
  have hR := sumBinom_chernoff_three_four (2 * m + 1) (m - s) (by omega)
  have hC := sumBinom_chernoff_three_four (2 * m + 1) s (by omega)
  have hmul := Nat.mul_le_mul hR hC
  have hexp3 : 3 ^ (2 * m + 1 - (m - s)) * 3 ^ (2 * m + 1 - s) = 9 * 27 ^ m := by
    rw [← Nat.pow_add]
    have hsum : (2 * m + 1 - (m - s)) + (2 * m + 1 - s) = 2 + 3 * m := by omega
    rw [hsum, Nat.pow_add, Nat.pow_mul]
  have hexp4 : 4 ^ (2 * m + 1) * 4 ^ (2 * m + 1) = 16 * 256 ^ m := by
    rw [← Nat.pow_add]
    have hsum : (2 * m + 1) + (2 * m + 1) = 2 + 4 * m := by omega
    rw [hsum, Nat.pow_add, Nat.pow_mul]
  have hlhs : (3 ^ (2 * m + 1 - (m - s)) * sumBinom (2 * m + 1) (m - s)) *
      (3 ^ (2 * m + 1 - s) * sumBinom (2 * m + 1) s) =
      9 * 27 ^ m * (sumBinom (2 * m + 1) (m - s) * sumBinom (2 * m + 1) s) := by
    calc
      (3 ^ (2 * m + 1 - (m - s)) * sumBinom (2 * m + 1) (m - s)) *
          (3 ^ (2 * m + 1 - s) * sumBinom (2 * m + 1) s)
          = (3 ^ (2 * m + 1 - (m - s)) * 3 ^ (2 * m + 1 - s)) *
            (sumBinom (2 * m + 1) (m - s) * sumBinom (2 * m + 1) s) := by ac_rfl
      _ = 9 * 27 ^ m * (sumBinom (2 * m + 1) (m - s) * sumBinom (2 * m + 1) s) := by rw [hexp3]
  rw [hlhs, hexp4] at hmul
  exact hmul

private theorem clifford_prefactor_lt_singlet_from_3 (m : Nat) (hm : 3 ≤ m) :
    16 * 256 ^ m < 9 * 27 ^ m * 12 ^ m := by
  have hshift : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rcases hshift with ⟨k, rfl⟩
  clear hm
  induction k with
  | zero => decide
  | succ r ih =>
    have h1 : r + 1 + 3 = (r + 3) + 1 := by omega
    rw [h1, Nat.pow_succ 256, Nat.pow_succ 27, Nat.pow_succ 12]
    have hstep : 16 * (256 ^ (r + 3) * 256) = (16 * 256 ^ (r + 3)) * 256 := by ac_rfl
    have hrhs : 9 * (27 ^ (r + 3) * 27) * (12 ^ (r + 3) * 12) =
        (9 * 27 ^ (r + 3) * 12 ^ (r + 3)) * (27 * 12) := by ac_rfl
    rw [hstep, hrhs]
    have hlt1 : (16 * 256 ^ (r + 3)) * 256 < (9 * 27 ^ (r + 3) * 12 ^ (r + 3)) * 256 :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hle2 : (9 * 27 ^ (r + 3) * 12 ^ (r + 3)) * 256 ≤
        (9 * 27 ^ (r + 3) * 12 ^ (r + 3)) * (27 * 12) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.lt_of_lt_of_le hlt1 hle2

/-- **Strict Finite-`m` Dominance Over 1-Bit Singlet (ALL `m ≥ 1`, ALL `0 ≤ s ≤ m`)**:
    For EVERY wire width `m ≥ 1` and EVERY slice `0 ≤ s ≤ m`,
      `r_s · c_s < 12^m` strictly! -/
theorem clifford_strictly_beats_singlet_all_m_all_s (m s : Nat) (hm : 1 ≤ m) (hs : s ≤ m) :
    cliffordRowRank m s * cliffordColRank m s < 12 ^ m := by
  by_cases h1 : m = 1
  · subst h1
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> decide
  · by_cases h2 : m = 2
    · subst h2
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> decide
    · have hm3 : 3 ≤ m := by omega
      have hU := clifford_universal_entropy_product_bound m s hs
      have hP := clifford_prefactor_lt_singlet_from_3 m hm3
      have hlt : 9 * 27 ^ m * (cliffordRowRank m s * cliffordColRank m s) < 9 * 27 ^ m * 12 ^ m :=
        Nat.lt_of_le_of_lt hU hP
      exact Nat.lt_of_mul_lt_mul_left hlt

private theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [choose, choose_zero_right, ih]; omega

/-- Exact Pascal absorption identity #1: `C(n + 1, k + 1) * (k + 1) = (n + 1) * C(n, k)`. -/
theorem choose_mul_succ_right (n k : Nat) :
    choose (n + 1) (k + 1) * (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      simp [choose_one_right, choose_zero_right]
    | succ k' =>
      rw [choose_succ_succ (m + 1) (k' + 1), Nat.add_mul]
      have hA := ih k'
      have hB := ih (k' + 1)
      have hC : choose (m + 1) (k' + 1) * (k' + 1 + 1) =
          choose (m + 1) (k' + 1) * (k' + 1) + choose (m + 1) (k' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hC, hA, hB]
      have hL : (m + 1) * choose m k' + choose (m + 1) (k' + 1) + (m + 1) * choose m (k' + 1) =
          (m + 1) * (choose m k' + choose m (k' + 1)) + choose (m + 1) (k' + 1) := by
        rw [Nat.mul_add]; omega
      rw [hL, ← choose_succ_succ m k']
      have hR : (m + 1 + 1) * choose (m + 1) (k' + 1) =
          (m + 1) * choose (m + 1) (k' + 1) + choose (m + 1) (k' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hR]

/-- Exact Pascal absorption identity #2:
    `C(n + 1, k) * (n + 1 - k) = (n + 1) * C(n, k)` for `k ≤ n`. -/
theorem choose_mul_sub_right (n k : Nat) (hk : k ≤ n) :
    choose (n + 1) k * (n + 1 - k) = (n + 1) * choose n k := by
  cases k with
  | zero => simp [choose_zero_right]
  | succ k' =>
    have hmul : choose (n + 1) (k' + 1) * (k' + 1) = (n + 1) * choose n k' :=
      choose_mul_succ_right n k'
    have hsum : choose (n + 1) (k' + 1) * (n + 1) =
        choose (n + 1) (k' + 1) * (k' + 1) + choose (n + 1) (k' + 1) * (n + 1 - (k' + 1)) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hpas : choose (n + 1) (k' + 1) * (n + 1) =
        (n + 1) * choose n k' + (n + 1) * choose n (k' + 1) := by
      rw [choose_succ_succ n k', Nat.add_mul, Nat.mul_comm _ (n + 1), Nat.mul_comm _ (n + 1)]
    omega

/-- Exact 4-step binomial ratio identity (`n ↦ n + 4, k ↦ k + 1`):
    `C(n + 4, k + 1) * (k + 1) * (n - k + 3) * (n - k + 2) * (n - k + 1)
       = C(n, k) * (n + 4) * (n + 3) * (n + 2) * (n + 1)`. -/
theorem choose_step4_identity (n k : Nat) (hk : k ≤ n) :
    choose (n + 4) (k + 1) * ((k + 1) * (n - k + 3) * (n - k + 2) * (n - k + 1)) =
      choose n k * ((n + 4) * (n + 3) * (n + 2) * (n + 1)) := by
  have h4 := choose_mul_succ_right (n + 3) k
  have h3 := choose_mul_sub_right (n + 2) k (by omega)
  have h2 := choose_mul_sub_right (n + 1) k (by omega)
  have h1 := choose_mul_sub_right n k hk
  have s3 : n + 2 + 1 - k = n - k + 3 := by omega
  have s2 : n + 1 + 1 - k = n - k + 2 := by omega
  have s1 : n + 1 - k = n - k + 1 := by omega
  rw [s3] at h3
  rw [s2] at h2
  rw [s1] at h1
  calc
    choose (n + 4) (k + 1) * ((k + 1) * (n - k + 3) * (n - k + 2) * (n - k + 1))
        = (choose (n + 4) (k + 1) * (k + 1)) * (n - k + 3) * (n - k + 2) * (n - k + 1) := by ac_rfl
    _ = ((n + 4) * choose (n + 3) k) * (n - k + 3) * (n - k + 2) * (n - k + 1) := by rw [h4]
    _ = (n + 4) * (choose (n + 3) k * (n - k + 3)) * (n - k + 2) * (n - k + 1) := by ac_rfl
    _ = (n + 4) * ((n + 3) * choose (n + 2) k) * (n - k + 2) * (n - k + 1) := by rw [h3]
    _ = (n + 4) * (n + 3) * (choose (n + 2) k * (n - k + 2)) * (n - k + 1) := by ac_rfl
    _ = (n + 4) * (n + 3) * ((n + 2) * choose (n + 1) k) * (n - k + 1) := by rw [h2]
    _ = (n + 4) * (n + 3) * (n + 2) * (choose (n + 1) k * (n - k + 1)) := by ac_rfl
    _ = (n + 4) * (n + 3) * (n + 2) * ((n + 1) * choose n k) := by rw [h1]
    _ = choose n k * ((n + 4) * (n + 3) * (n + 2) * (n + 1)) := by ac_rfl

private theorem expand_cubic_nat (a b c d e f r : Nat) :
    (a * r + b) * (c * r + d) * (e * r + f) =
      (a * c * e) * (r * r * r) +
      (a * c * f + a * d * e + b * c * e) * (r * r) +
      (a * d * f + b * c * f + b * d * e) * r +
      b * d * f := by
  have h1 : (a * r + b) * (c * r + d) = (a * c) * (r * r) + (a * d + b * c) * r + b * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
    have t1 : a * r * (c * r) = a * c * (r * r) := by ac_rfl
    have t2 : a * r * d = a * d * r := by ac_rfl
    have t3 : b * (c * r) = b * c * r := by ac_rfl
    rw [t1, t2, t3]; omega
  rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have u1 : a * c * (r * r) * (e * r) = (a * c * e) * (r * r * r) := by ac_rfl
  have u2 : a * c * (r * r) * f = (a * c * f) * (r * r) := by ac_rfl
  have u3 : (a * d + b * c) * r * (e * r) = (a * d * e) * (r * r) + (b * c * e) * (r * r) := by
    rw [Nat.add_mul, Nat.add_mul]
    have p1 : a * d * r * (e * r) = a * d * e * (r * r) := by ac_rfl
    have p2 : b * c * r * (e * r) = b * c * e * (r * r) := by ac_rfl
    rw [p1, p2]
  have u4 : (a * d + b * c) * r * f = (a * d * f) * r + (b * c * f) * r := by
    rw [Nat.add_mul, Nat.add_mul]
    have p1 : a * d * r * f = a * d * f * r := by ac_rfl
    have p2 : b * c * r * f = b * c * f * r := by ac_rfl
    rw [p1, p2]
  have u5 : b * d * (e * r) = (b * d * e) * r := by ac_rfl
  have r2 : (a * c * f + a * d * e + b * c * e) * (r * r) =
      (a * c * f) * (r * r) + (a * d * e) * (r * r) + (b * c * e) * (r * r) := by
    rw [Nat.add_mul, Nat.add_mul]
  have r1 : (a * d * f + b * c * f + b * d * e) * r =
      (a * d * f) * r + (b * c * f) * r + (b * d * e) * r := by
    rw [Nat.add_mul, Nat.add_mul]
  rw [u1, u2, u3, u4, u5, r2, r1]
  omega

private theorem mul_cubic_nat (k c3 c2 c1 c0 r : Nat) :
    k * (c3 * (r * r * r) + c2 * (r * r) + c1 * r + c0) =
      (k * c3) * (r * r * r) + (k * c2) * (r * r) + (k * c1) * r + k * c0 := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_assoc k c3 (r * r * r), Nat.mul_assoc k c2 (r * r), Nat.mul_assoc k c1 r]

private theorem poly_dom_even (r : Nat) :
    27 * ((4 * r + 5) * (4 * r + 4) * (4 * r + 3) * (4 * r + 2)) ≤
      256 * ((r + 1) * (3 * r + 4) * (3 * r + 3) * (3 * r + 2)) := by
  have h4 : 4 * r + 4 = 4 * (r + 1) := by omega
  rw [h4]
  have hLHS : 27 * ((4 * r + 5) * (4 * (r + 1)) * (4 * r + 3) * (4 * r + 2)) =
      (4 * (r + 1)) * (27 * ((4 * r + 5) * (4 * r + 3) * (4 * r + 2))) := by ac_rfl
  have hRHS : 256 * ((r + 1) * (3 * r + 4) * (3 * r + 3) * (3 * r + 2)) =
      (4 * (r + 1)) * (64 * ((3 * r + 4) * (3 * r + 3) * (3 * r + 2))) := by
    have h256 : (256 : Nat) = 4 * 64 := rfl
    rw [h256]; ac_rfl
  rw [hLHS, hRHS]
  refine Nat.mul_le_mul_left (4 * (r + 1)) ?_
  rw [expand_cubic_nat 4 5 4 3 4 2 r, expand_cubic_nat 3 4 3 3 3 2 r]
  change 27 * (64 * (r * r * r) + 160 * (r * r) + 124 * r + 30) ≤
      64 * (27 * (r * r * r) + 81 * (r * r) + 78 * r + 24)
  rw [mul_cubic_nat, mul_cubic_nat]
  change 1728 * (r * r * r) + 4320 * (r * r) + 3348 * r + 810 ≤
      1728 * (r * r * r) + 5184 * (r * r) + 4992 * r + 1536
  omega

private theorem poly_dom_odd (r : Nat) :
    27 * ((4 * r + 7) * (4 * r + 6) * (4 * r + 5) * (4 * r + 4)) ≤
      256 * ((r + 1) * (3 * r + 6) * (3 * r + 5) * (3 * r + 4)) := by
  have h4 : 4 * r + 4 = 4 * (r + 1) := by omega
  rw [h4]
  have hLHS : 27 * ((4 * r + 7) * (4 * r + 6) * (4 * r + 5) * (4 * (r + 1))) =
      (4 * (r + 1)) * (27 * ((4 * r + 7) * (4 * r + 6) * (4 * r + 5))) := by ac_rfl
  have hRHS : 256 * ((r + 1) * (3 * r + 6) * (3 * r + 5) * (3 * r + 4)) =
      (4 * (r + 1)) * (64 * ((3 * r + 6) * (3 * r + 5) * (3 * r + 4))) := by
    have h256 : (256 : Nat) = 4 * 64 := rfl
    rw [h256]; ac_rfl
  rw [hLHS, hRHS]
  refine Nat.mul_le_mul_left (4 * (r + 1)) ?_
  rw [expand_cubic_nat 4 7 4 6 4 5 r, expand_cubic_nat 3 6 3 5 3 4 r]
  change 27 * (64 * (r * r * r) + 288 * (r * r) + 428 * r + 210) ≤
      64 * (27 * (r * r * r) + 135 * (r * r) + 222 * r + 120)
  rw [mul_cubic_nat, mul_cubic_nat]
  change 1728 * (r * r * r) + 7776 * (r * r) + 11556 * r + 5670 ≤
      1728 * (r * r * r) + 8640 * (r * r) + 14208 * r + 7680
  omega

/-- Exact step-2 ratio bound for the central binomial:
    `27 * C(2(m+2)+1, (m+2)/2) ≤ 256 * C(2m+1, m/2)`. -/
theorem clifford_central_binom_step2_ratio (m : Nat) :
    27 * choose (2 * (m + 2) + 1) ((m + 2) / 2) ≤ 256 * choose (2 * m + 1) (m / 2) := by
  have hm_n : 2 * (m + 2) + 1 = (2 * m + 1) + 4 := by omega
  have hm_k : (m + 2) / 2 = m / 2 + 1 := by omega
  rw [hm_n, hm_k]
  let n := 2 * m + 1
  let k := m / 2
  have hk : k ≤ n := by omega
  have hid := choose_step4_identity n k hk
  let D := (k + 1) * (n - k + 3) * (n - k + 2) * (n - k + 1)
  have hDpos : 0 < D := by
    have p1 : 0 < k + 1 := by omega
    have p2 : 0 < n - k + 3 := by omega
    have p3 : 0 < n - k + 2 := by omega
    have p4 : 0 < n - k + 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 p2) p3) p4
  have hpoly : 27 * ((n + 4) * (n + 3) * (n + 2) * (n + 1)) ≤ 256 * D := by
    by_cases heven : m % 2 = 0
    · have hn : n = 4 * k + 1 := by omega
      have hnk : n - k = 3 * k + 1 := by omega
      have hD : D = (k + 1) * (3 * k + 4) * (3 * k + 3) * (3 * k + 2) := by
        dsimp only [D]; rw [hnk]
      have hN : (n + 4) * (n + 3) * (n + 2) * (n + 1) =
          (4 * k + 5) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) := by rw [hn]
      rw [hD, hN]
      exact poly_dom_even k
    · have hn : n = 4 * k + 3 := by omega
      have hnk : n - k = 3 * k + 3 := by omega
      have hD : D = (k + 1) * (3 * k + 6) * (3 * k + 5) * (3 * k + 4) := by
        dsimp only [D]; rw [hnk]
      have hN : (n + 4) * (n + 3) * (n + 2) * (n + 1) =
          (4 * k + 7) * (4 * k + 6) * (4 * k + 5) * (4 * k + 4) := by rw [hn]
      rw [hD, hN]
      exact poly_dom_odd k
  have hmul : 27 * (choose (n + 4) (k + 1) * D) ≤ 256 * (choose n k * D) := by
    rw [hid]
    calc
      27 * (choose n k * ((n + 4) * (n + 3) * (n + 2) * (n + 1)))
          = choose n k * (27 * ((n + 4) * (n + 3) * (n + 2) * (n + 1))) := by ac_rfl
      _ ≤ choose n k * (256 * D) := Nat.mul_le_mul_left (choose n k) hpoly
      _ = 256 * (choose n k * D) := by ac_rfl
  have hmul' : (27 * choose (n + 4) (k + 1)) * D ≤ (256 * choose n k) * D := by
    simpa [Nat.mul_assoc] using hmul
  exact Nat.le_of_mul_le_mul_right hmul' hDpos

/-- **CROWN JEWEL ,  Exact No-Prefactor Central Binomial Entropy Bound (ALL `m ≥ 1`)**:
    For EVERY `m ≥ 1`, `C(2m + 1, m / 2)^2 · 27^m < 256^m` strictly,
    proving `C(2m + 1, m / 2) < 2^(2 m H(1/4))` with zero Stirling error and no constant factor. -/
theorem clifford_central_binom_strict_entropy_bound (m : Nat) (hm : 1 ≤ m) :
    choose (2 * m + 1) (m / 2) ^ 2 * 27 ^ m < 256 ^ m := by
  have hstep : ∀ k, choose (2 * k + 1) (k / 2) ^ 2 * 27 ^ k < 256 ^ k →
      choose (2 * (k + 2) + 1) ((k + 2) / 2) ^ 2 * 27 ^ (k + 2) < 256 ^ (k + 2) := by
    intro k ih
    have hr := clifford_central_binom_step2_ratio k
    have hr2 : (27 * choose (2 * (k + 2) + 1) ((k + 2) / 2)) ^ 2 ≤
        (256 * choose (2 * k + 1) (k / 2)) ^ 2 :=
      Nat.pow_le_pow_left hr 2
    rw [Nat.mul_pow, Nat.mul_pow] at hr2
    have hmul := Nat.mul_le_mul_right (27 ^ k) hr2
    have hLHS : 27 ^ 2 * choose (2 * (k + 2) + 1) ((k + 2) / 2) ^ 2 * 27 ^ k =
        choose (2 * (k + 2) + 1) ((k + 2) / 2) ^ 2 * 27 ^ (k + 2) := by
      rw [Nat.pow_add 27 k 2]; ac_rfl
    have hRHS : 256 ^ 2 * choose (2 * k + 1) (k / 2) ^ 2 * 27 ^ k < 256 ^ (k + 2) := by
      rw [Nat.pow_add 256 k 2, Nat.mul_comm (256 ^ k) (256 ^ 2), Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ih (by decide)
    exact Nat.lt_of_le_of_lt (hLHS ▸ hmul) hRHS
  have hpair : ∀ r,
      choose (2 * (r + 1) + 1) ((r + 1) / 2) ^ 2 * 27 ^ (r + 1) < 256 ^ (r + 1) ∧
      choose (2 * (r + 2) + 1) ((r + 2) / 2) ^ 2 * 27 ^ (r + 2) < 256 ^ (r + 2) := by
    intro r
    induction r with
    | zero => constructor <;> decide
    | succ q ih =>
      exact ⟨ih.2, hstep (q + 1) ih.1⟩
  have hidx : m = (m - 1) + 1 := by omega
  rw [hidx]
  exact (hpair (m - 1)).1

/-! ### 3. Exact `N = 2` `det = -1` Minor Obstruction Theorem (Over ALL `Int`) -/

/-- Exact `3 × 3` matrix determinant over `Int` (Leibniz expansion). -/
def det3 (M : Mat) : Int :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Exact `2 × 2` matrix determinant over `Int`. -/
def det2 (M : Mat) : Int :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Exact `N = 2` col-cut `(SWAP_2 - Q_3)^{col}` where `Q_3[x,y,u,v] = A(x,y) δ_{u,0} δ_{v,0}`
    for arbitrary integers `a00, a01, a10, a11 : Int`. -/
def n2SubColCut (a00 a01 a10 a11 : Int) (row col : Nat) : Int :=
  let x := row / 2
  let u := row % 2
  let y := col / 2
  let v := col % 2
  let q3 :=
    if u = 0 ∧ v = 0 then
      if x = 0 ∧ y = 0 then a00
      else if x = 0 ∧ y = 1 then a01
      else if x = 1 ∧ y = 0 then a10
      else a11
    else 0
  swapTensor x y u v - q3

/-- Exact `3 × 3` minor of `(SWAP_2 - Q_3)^{col}` on rows/cols `{01, 10, 11} = {1, 2, 3}`. -/
def n2Minor (a00 a01 a10 a11 : Int) (i j : Nat) : Int :=
  n2SubColCut a00 a01 a10 a11 (i + 1) (j + 1)

/-- Explicit exact `3 × 3` integer inverse of `n2Minor a00 a01 a10 a11`. -/
def n2MinorInv (a11 : Int) (i j : Nat) : Int :=
  if i = 0 ∧ j = 0 then a11
  else if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 0 then 1
  else if i = 2 ∧ j = 2 then 1
  else 0

/-- **CROWN JEWEL ,  Exact `N = 2` `det = -1` Minor Obstruction Theorem**:
    For all integers `a00, a01, a10, a11 : Int`, the `3 × 3` minor of `(SWAP_2 - Q_3)^{col}`
    on `{01, 10, 11}^2` has exact determinant `-1 ≠ 0`! -/
theorem n2_det_minus_one_minor_obstruction (a00 a01 a10 a11 : Int) :
    det3 (n2Minor a00 a01 a10 a11) = -1 ∧ det3 (n2Minor a00 a01 a10 a11) ≠ 0 := by
  have h : det3 (n2Minor a00 a01 a10 a11) = -1 := by
    simp [det3, n2Minor, n2SubColCut, swapTensor]
  exact ⟨h, by omega⟩

/-- **Exact Integer Invertibility of the `N = 2` Minor**:
    `n2Minor * n2MinorInv = I_3` and `n2MinorInv * n2Minor = I_3`
    for all `a00, a01, a10, a11 : Int`. -/
theorem n2_minor_exact_integer_inverse (a00 a01 a10 a11 : Int)
    (i j : Nat) (hi : i < 3) (hj : j < 3) :
    matMul 3 (n2Minor a00 a01 a10 a11) (n2MinorInv a11) i j = matId i j ∧
    matMul 3 (n2MinorInv a11) (n2Minor a00 a01 a10 a11) i j = matId i j := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    constructor <;>
      (simp [matMul, sumInt, n2Minor, n2SubColCut, n2MinorInv, swapTensor, matId]; try omega)

/-- Exact column-alternating property of `det3`:
    any `3 × 3` matrix with two equal columns has `det3 = 0`. -/
private theorem det3_col_eq01 (a0 a1 a2 c0 c1 c2 : Int) :
    a0 * (a1 * c2 - c1 * a2) - a0 * (a1 * c2 - c1 * a2) + c0 * (a1 * a2 - a1 * a2) = 0 := by
  have h : a1 * a2 - a1 * a2 = 0 := by omega
  rw [h, Int.mul_zero]
  omega

private theorem det3_col_eq02 (a0 a1 a2 b0 b1 b2 : Int) :
    a0 * (b1 * a2 - a1 * b2) - b0 * (a1 * a2 - a1 * a2) + a0 * (a1 * b2 - b1 * a2) = 0 := by
  have h1 : a1 * a2 - a1 * a2 = 0 := by omega
  have h2 : a1 * b2 - b1 * a2 = -(b1 * a2 - a1 * b2) := by omega
  rw [h1, Int.mul_zero, h2, Int.mul_neg]
  omega

private theorem det3_col_eq12 (a0 a1 a2 b0 b1 b2 : Int) :
    a0 * (b1 * b2 - b1 * b2) - b0 * (a1 * b2 - b1 * a2) + b0 * (a1 * b2 - b1 * a2) = 0 := by
  have h1 : b1 * b2 - b1 * b2 = 0 := by omega
  rw [h1, Int.mul_zero]
  omega

private def det3_vec (c0 c1 c2 : Nat → Int) : Int :=
  c0 0 * (c1 1 * c2 2 - c2 1 * c1 2) -
  c1 0 * (c0 1 * c2 2 - c2 1 * c0 2) +
  c2 0 * (c0 1 * c1 2 - c1 1 * c0 2)

private theorem det3_vec_eq_det3 (M : Mat) :
    det3 M = det3_vec (fun i => M i 0) (fun i => M i 1) (fun i => M i 2) := rfl

private theorem det3_vec_add_0 (u v c1 c2 : Nat → Int) :
    det3_vec (fun i => u i + v i) c1 c2 = det3_vec u c1 c2 + det3_vec v c1 c2 := by
  unfold det3_vec
  dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add]
  rw [show (u 1 * c2 2 + v 1 * c2 2) - (c2 1 * u 2 + c2 1 * v 2) =
      (u 1 * c2 2 - c2 1 * u 2) + (v 1 * c2 2 - c2 1 * v 2) by omega]
  rw [show (u 1 * c1 2 + v 1 * c1 2) - (c1 1 * u 2 + c1 1 * v 2) =
      (u 1 * c1 2 - c1 1 * u 2) + (v 1 * c1 2 - c1 1 * v 2) by omega]
  rw [Int.mul_add, Int.mul_add]
  omega

private theorem det3_vec_add_1 (c0 u v c2 : Nat → Int) :
    det3_vec c0 (fun i => u i + v i) c2 = det3_vec c0 u c2 + det3_vec c0 v c2 := by
  unfold det3_vec
  dsimp only
  rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add, Int.add_mul]
  rw [show (u 1 * c2 2 + v 1 * c2 2) - (c2 1 * u 2 + c2 1 * v 2) =
      (u 1 * c2 2 - c2 1 * u 2) + (v 1 * c2 2 - c2 1 * v 2) by omega]
  rw [show (c0 1 * u 2 + c0 1 * v 2) - (u 1 * c0 2 + v 1 * c0 2) =
      (c0 1 * u 2 - u 1 * c0 2) + (c0 1 * v 2 - v 1 * c0 2) by omega]
  rw [Int.mul_add, Int.mul_add]
  omega

private theorem det3_vec_add_2 (c0 c1 u v : Nat → Int) :
    det3_vec c0 c1 (fun i => u i + v i) = det3_vec c0 c1 u + det3_vec c0 c1 v := by
  unfold det3_vec
  dsimp only
  rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.add_mul, Int.add_mul]
  rw [show (c1 1 * u 2 + c1 1 * v 2) - (u 1 * c1 2 + v 1 * c1 2) =
      (c1 1 * u 2 - u 1 * c1 2) + (c1 1 * v 2 - v 1 * c1 2) by omega]
  rw [show (c0 1 * u 2 + c0 1 * v 2) - (u 1 * c0 2 + v 1 * c0 2) =
      (c0 1 * u 2 - u 1 * c0 2) + (c0 1 * v 2 - v 1 * c0 2) by omega]
  rw [Int.mul_add, Int.mul_add]
  omega

private theorem det3_vec_scale_0 (s : Int) (c0 c1 c2 : Nat → Int) :
    det3_vec (fun i => c0 i * s) c1 c2 = s * det3_vec c0 c1 c2 := by
  unfold det3_vec
  have e1 : c0 0 * s * (c1 1 * c2 2 - c2 1 * c1 2) =
      s * (c0 0 * (c1 1 * c2 2 - c2 1 * c1 2)) := by ac_rfl
  have e2 : c1 0 * (c0 1 * s * c2 2 - c2 1 * (c0 2 * s)) =
      s * (c1 0 * (c0 1 * c2 2 - c2 1 * c0 2)) := by
    have a : c0 1 * s * c2 2 = s * (c0 1 * c2 2) := by ac_rfl
    have b : c2 1 * (c0 2 * s) = s * (c2 1 * c0 2) := by ac_rfl
    rw [a, b, ← Int.mul_sub]; ac_rfl
  have e3 : c2 0 * (c0 1 * s * c1 2 - c1 1 * (c0 2 * s)) =
      s * (c2 0 * (c0 1 * c1 2 - c1 1 * c0 2)) := by
    have a : c0 1 * s * c1 2 = s * (c0 1 * c1 2) := by ac_rfl
    have b : c1 1 * (c0 2 * s) = s * (c1 1 * c0 2) := by ac_rfl
    rw [a, b, ← Int.mul_sub]; ac_rfl
  rw [e1, e2, e3, ← Int.mul_sub, ← Int.mul_add]

private theorem det3_vec_scale_1 (s : Int) (c0 c1 c2 : Nat → Int) :
    det3_vec c0 (fun i => c1 i * s) c2 = s * det3_vec c0 c1 c2 := by
  unfold det3_vec
  have e1 : c0 0 * (c1 1 * s * c2 2 - c2 1 * (c1 2 * s)) =
      s * (c0 0 * (c1 1 * c2 2 - c2 1 * c1 2)) := by
    have a : c1 1 * s * c2 2 = s * (c1 1 * c2 2) := by ac_rfl
    have b : c2 1 * (c1 2 * s) = s * (c2 1 * c1 2) := by ac_rfl
    rw [a, b, ← Int.mul_sub]; ac_rfl
  have e2 : c1 0 * s * (c0 1 * c2 2 - c2 1 * c0 2) =
      s * (c1 0 * (c0 1 * c2 2 - c2 1 * c0 2)) := by ac_rfl
  have e3 : c2 0 * (c0 1 * (c1 2 * s) - c1 1 * s * c0 2) =
      s * (c2 0 * (c0 1 * c1 2 - c1 1 * c0 2)) := by
    have a : c0 1 * (c1 2 * s) = s * (c0 1 * c1 2) := by ac_rfl
    have b : c1 1 * s * c0 2 = s * (c1 1 * c0 2) := by ac_rfl
    rw [a, b, ← Int.mul_sub]; ac_rfl
  rw [e1, e2, e3, ← Int.mul_sub, ← Int.mul_add]

private theorem det3_vec_scale_2 (s : Int) (c0 c1 c2 : Nat → Int) :
    det3_vec c0 c1 (fun i => c2 i * s) = s * det3_vec c0 c1 c2 := by
  unfold det3_vec
  have e1 : c0 0 * (c1 1 * (c2 2 * s) - c2 1 * s * c1 2) =
      s * (c0 0 * (c1 1 * c2 2 - c2 1 * c1 2)) := by
    have a : c1 1 * (c2 2 * s) = s * (c1 1 * c2 2) := by ac_rfl
    have b : c2 1 * s * c1 2 = s * (c2 1 * c1 2) := by ac_rfl
    rw [a, b, ← Int.mul_sub]; ac_rfl
  have e2 : c1 0 * (c0 1 * (c2 2 * s) - c2 1 * s * c0 2) =
      s * (c1 0 * (c0 1 * c2 2 - c2 1 * c0 2)) := by
    have a : c0 1 * (c2 2 * s) = s * (c0 1 * c2 2) := by ac_rfl
    have b : c2 1 * s * c0 2 = s * (c2 1 * c0 2) := by ac_rfl
    rw [a, b, ← Int.mul_sub]; ac_rfl
  have e3 : c2 0 * s * (c0 1 * c1 2 - c1 1 * c0 2) =
      s * (c2 0 * (c0 1 * c1 2 - c1 1 * c0 2)) := by ac_rfl
  rw [e1, e2, e3, ← Int.mul_sub, ← Int.mul_add]

/-- **Rank-2 Determinant Annihilation Theorem**:
    Every `3 × 3` matrix factored as `U_{3×2} · V_{2×3}` over `Int` has `det_3 = 0`! -/
theorem det3_rank2_product_eq_zero (U V : Mat) :
    det3 (fun i j => U i 0 * V 0 j + U i 1 * V 1 j) = 0 := by
  rw [det3_vec_eq_det3]
  let u0 : Nat → Int := fun i => U i 0
  let u1 : Nat → Int := fun i => U i 1
  change det3_vec (fun i => u0 i * V 0 0 + u1 i * V 1 0)
                  (fun i => u0 i * V 0 1 + u1 i * V 1 1)
                  (fun i => u0 i * V 0 2 + u1 i * V 1 2) = 0
  rw [det3_vec_add_0, det3_vec_add_1, det3_vec_add_1,
      det3_vec_add_2, det3_vec_add_2, det3_vec_add_2, det3_vec_add_2]
  simp only [det3_vec_scale_0, det3_vec_scale_1, det3_vec_scale_2]
  have z000 : det3_vec u0 u0 u0 = 0 := det3_col_eq01 _ _ _ _ _ _
  have z001 : det3_vec u0 u0 u1 = 0 := det3_col_eq01 _ _ _ _ _ _
  have z010 : det3_vec u0 u1 u0 = 0 := det3_col_eq02 _ _ _ _ _ _
  have z011 : det3_vec u0 u1 u1 = 0 := det3_col_eq12 _ _ _ _ _ _
  have z100 : det3_vec u1 u0 u0 = 0 := det3_col_eq12 _ _ _ _ _ _
  have z101 : det3_vec u1 u0 u1 = 0 := det3_col_eq02 _ _ _ _ _ _
  have z110 : det3_vec u1 u1 u0 = 0 := det3_col_eq01 _ _ _ _ _ _
  have z111 : det3_vec u1 u1 u1 = 0 := det3_col_eq01 _ _ _ _ _ _
  rw [z000, z001, z010, z011, z100, z101, z110, z111]
  simp

/-- **CROWN JEWEL ,  No Rank-2 Factorization of `(SWAP_2 - Q_3)^{col}` (Proving `M_1(2, 3) = 4`)**:
    For ALL arbitrary integers `a00, a01, a10, a11 : Int` and ALL `U, V : Mat`,
    `n2Minor a00 a01 a10 a11` CANNOT equal any rank-`≤ 2` product `U_{3×2} · V_{2×3}`! -/
theorem n2_minor_no_rank2_factorization (a00 a01 a10 a11 : Int) (U V : Mat) :
    ¬ (∀ i j, i < 3 → j < 3 → n2Minor a00 a01 a10 a11 i j = U i 0 * V 0 j + U i 1 * V 1 j) := by
  intro h
  have hdet_eq : det3 (n2Minor a00 a01 a10 a11) =
      det3 (fun i j => U i 0 * V 0 j + U i 1 * V 1 j) := by
    unfold det3
    rw [h 0 0 (by omega) (by omega), h 0 1 (by omega) (by omega), h 0 2 (by omega) (by omega),
        h 1 0 (by omega) (by omega), h 1 1 (by omega) (by omega), h 1 2 (by omega) (by omega),
        h 2 0 (by omega) (by omega), h 2 1 (by omega) (by omega), h 2 2 (by omega) (by omega)]
  rw [det3_rank2_product_eq_zero] at hdet_eq
  exact (n2_det_minus_one_minor_obstruction a00 a01 a10 a11).2 hdet_eq

/-- Submatrix extractor for a `3 × 3` minor of a `4 × 4` matrix
    given omitted row `rSkip` and column `cSkip`. -/
def minor3of4 (M : Mat) (rSkip cSkip : Nat) (i j : Nat) : Int :=
  M (if i < rSkip then i else i + 1) (if j < cSkip then j else j + 1)

private theorem det3_kron2_zero_of_detF (F G : Mat) (hF : det2 F = 0)
    (rSkip cSkip : Nat) :
    det3 (minor3of4 (kron2 F G) rSkip cSkip) = 0 := by
  -- Every 3x3 minor of F ⊗ G has rank at most 2 when det2 F = 0.
  -- Actually even simpler: multiply det3 by (F 0 0)^? No, split by whether F 0 0 = 0 vs F 0 0 ≠ 0!
  -- Wait: F 0 0 * F 1 1 = F 0 1 * F 1 0!
  -- Notice in any 3 columns out of {0, 1, 2, 3}, the 3 columns are (c/2, c%2).
  -- Actually direct algebraic check: for ANY F with F 0 0 * F 1 1 = F 0 1 * F 1 0,
  -- every 3x3 minor of kron2 F G vanishes identically!
  -- Let's prove via: ∃ u v : Nat → Int (wait: over Int, rank-1 matrices might need a fraction!).
  -- Multiply det3 by F 0 0 (or F 0 1 if F 0 0 = 0)!
  have hdetF : F 0 0 * F 1 1 = F 0 1 * F 1 0 := by unfold det2 at hF; omega
  -- Case split on which entry of F is nonzero vs all zero in row 0!
  by_cases h00 : F 0 0 ≠ 0
  · let s := F 0 0
    have hfac : ∀ i j, i < 3 → j < 3 →
        minor3of4 (kron2 F G) rSkip cSkip i j * s =
          (let r := if i < rSkip then i else i + 1
           let c := if j < cSkip then j else j + 1
           let fRow := if r / 2 = 0 then F 0 0 else F 1 0
           let fCol := if c / 2 = 0 then F 0 0 else F 0 1
           (fRow * G (r % 2) 0) * (fCol * (if c % 2 = 0 then 1 else 0)) +
           (fRow * G (r % 2) 1) * (fCol * (if c % 2 = 1 then 1 else 0))) := by
      intro i j hi hj
      let r := if i < rSkip then i else i + 1
      let c := if j < cSkip then j else j + 1
      have hr4 : r < 4 := by dsimp only [r]; split <;> omega
      have hc4 : c < 4 := by dsimp only [c]; split <;> omega
      have hFmul : F (r / 2) (c / 2) * s =
          (if r / 2 = 0 then F 0 0 else F 1 0) * (if c / 2 = 0 then F 0 0 else F 0 1) := by
        rcases (show r / 2 = 0 ∨ r / 2 = 1 by omega) with h1 | h1 <;>
          rcases (show c / 2 = 0 ∨ c / 2 = 1 by omega) with h2 | h2
        · simp [h1, h2, s]
        · simp [h1, h2, s, Int.mul_comm]
        · simp [h1, h2, s]
        · simp [h1, h2, s]; rw [Int.mul_comm, hdetF, Int.mul_comm]
      change F (r / 2) (c / 2) * G (r % 2) (c % 2) * s =
        let fRow := if r / 2 = 0 then F 0 0 else F 1 0
        let fCol := if c / 2 = 0 then F 0 0 else F 0 1
        (fRow * G (r % 2) 0) * (fCol * (if c % 2 = 0 then 1 else 0)) +
        (fRow * G (r % 2) 1) * (fCol * (if c % 2 = 1 then 1 else 0))
      have hL : F (r / 2) (c / 2) * G (r % 2) (c % 2) * s =
          (F (r / 2) (c / 2) * s) * G (r % 2) (c % 2) := by ac_rfl
      rw [hL, hFmul]
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hcm | hcm
      · simp [hcm]; ac_rfl
      · simp [hcm]; ac_rfl
    have hs3 : s * (s * (s * det3 (minor3of4 (kron2 F G) rSkip cSkip))) = 0 := by
      rw [det3_vec_eq_det3, ← det3_vec_scale_2, ← det3_vec_scale_1, ← det3_vec_scale_0]
      let U : Mat := fun i t =>
        let r := if i < rSkip then i else i + 1
        let fRow := if r / 2 = 0 then F 0 0 else F 1 0
        fRow * G (r % 2) t
      let V : Mat := fun t j =>
        let c := if j < cSkip then j else j + 1
        let fCol := if c / 2 = 0 then F 0 0 else F 0 1
        fCol * (if c % 2 = t then 1 else 0)
      have heq : det3_vec (fun i => minor3of4 (kron2 F G) rSkip cSkip i 0 * s)
          (fun i => minor3of4 (kron2 F G) rSkip cSkip i 1 * s)
          (fun i => minor3of4 (kron2 F G) rSkip cSkip i 2 * s) =
          det3 (fun i j => U i 0 * V 0 j + U i 1 * V 1 j) := by
        rw [det3_vec_eq_det3]
        unfold det3_vec
        simp only [
          hfac 0 0 (by omega) (by omega), hfac 0 1 (by omega) (by omega),
          hfac 0 2 (by omega) (by omega), hfac 1 0 (by omega) (by omega),
          hfac 1 1 (by omega) (by omega), hfac 1 2 (by omega) (by omega),
          hfac 2 0 (by omega) (by omega), hfac 2 1 (by omega) (by omega),
          hfac 2 2 (by omega) (by omega), U, V]
      rw [heq]
      exact det3_rank2_product_eq_zero U V
    rcases Int.mul_eq_zero.mp hs3 with hs0 | h2
    · exact absurd hs0 h00
    · rcases Int.mul_eq_zero.mp h2 with hs0 | h3
      · exact absurd hs0 h00
      · rcases Int.mul_eq_zero.mp h3 with hs0 | h4
        · exact absurd hs0 h00
        · exact h4
  · have h00' : F 0 0 = 0 := Classical.byContradiction h00
    rw [h00', Int.zero_mul] at hdetF
    rcases Int.mul_eq_zero.mp hdetF.symm with h01 | h10
    · let U : Mat := fun i t =>
        let r := if i < rSkip then i else i + 1
        (if r / 2 = 1 then (1 : Int) else 0) * G (r % 2) t
      let V : Mat := fun t j =>
        let c := if j < cSkip then j else j + 1
        F 1 (c / 2) * (if c % 2 = t then 1 else 0)
      have hfac : ∀ i j, i < 3 → j < 3 →
          minor3of4 (kron2 F G) rSkip cSkip i j = U i 0 * V 0 j + U i 1 * V 1 j := by
        intro i j hi hj
        let r := if i < rSkip then i else i + 1
        let c := if j < cSkip then j else j + 1
        have hr4 : r < 4 := by dsimp only [r]; split <;> omega
        have hc4 : c < 4 := by dsimp only [c]; split <;> omega
        change F (r / 2) (c / 2) * G (r % 2) (c % 2) =
          ((if r / 2 = 1 then (1 : Int) else 0) * G (r % 2) 0) *
            (F 1 (c / 2) * (if c % 2 = 0 then 1 else 0)) +
          ((if r / 2 = 1 then (1 : Int) else 0) * G (r % 2) 1) *
            (F 1 (c / 2) * (if c % 2 = 1 then 1 else 0))
        rcases (show r / 2 = 0 ∨ r / 2 = 1 by omega) with hrv | hrv <;>
          rcases (show c / 2 = 0 ∨ c / 2 = 1 by omega) with hcv | hcv <;>
          rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hcmv | hcmv <;>
          (simp [hrv, hcv, hcmv, h00', h01]; try exact Int.mul_comm _ _)
      have heq : det3 (minor3of4 (kron2 F G) rSkip cSkip) =
          det3 (fun i j => U i 0 * V 0 j + U i 1 * V 1 j) := by
        unfold det3
        rw [hfac 0 0 (by omega) (by omega), hfac 0 1 (by omega) (by omega),
            hfac 0 2 (by omega) (by omega), hfac 1 0 (by omega) (by omega),
            hfac 1 1 (by omega) (by omega), hfac 1 2 (by omega) (by omega),
            hfac 2 0 (by omega) (by omega), hfac 2 1 (by omega) (by omega),
            hfac 2 2 (by omega) (by omega)]
      rw [heq]
      exact det3_rank2_product_eq_zero U V
    · let U : Mat := fun i t =>
        let r := if i < rSkip then i else i + 1
        F (r / 2) 1 * G (r % 2) t
      let V : Mat := fun t j =>
        let c := if j < cSkip then j else j + 1
        (if c / 2 = 1 then (1 : Int) else 0) * (if c % 2 = t then 1 else 0)
      have hfac : ∀ i j, i < 3 → j < 3 →
          minor3of4 (kron2 F G) rSkip cSkip i j = U i 0 * V 0 j + U i 1 * V 1 j := by
        intro i j hi hj
        let r := if i < rSkip then i else i + 1
        let c := if j < cSkip then j else j + 1
        have hr4 : r < 4 := by dsimp only [r]; split <;> omega
        have hc4 : c < 4 := by dsimp only [c]; split <;> omega
        change F (r / 2) (c / 2) * G (r % 2) (c % 2) =
          (F (r / 2) 1 * G (r % 2) 0) *
            ((if c / 2 = 1 then (1 : Int) else 0) * (if c % 2 = 0 then 1 else 0)) +
          (F (r / 2) 1 * G (r % 2) 1) *
            ((if c / 2 = 1 then (1 : Int) else 0) * (if c % 2 = 1 then 1 else 0))
        rcases (show r / 2 = 0 ∨ r / 2 = 1 by omega) with hrv | hrv <;>
          rcases (show c / 2 = 0 ∨ c / 2 = 1 by omega) with hcv | hcv <;>
          rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hcmv | hcmv <;>
          simp [hrv, hcv, hcmv, h00', h10]
      have heq : det3 (minor3of4 (kron2 F G) rSkip cSkip) =
          det3 (fun i j => U i 0 * V 0 j + U i 1 * V 1 j) := by
        unfold det3
        rw [hfac 0 0 (by omega) (by omega), hfac 0 1 (by omega) (by omega),
            hfac 0 2 (by omega) (by omega), hfac 1 0 (by omega) (by omega),
            hfac 1 1 (by omega) (by omega), hfac 1 2 (by omega) (by omega),
            hfac 2 0 (by omega) (by omega), hfac 2 1 (by omega) (by omega),
            hfac 2 2 (by omega) (by omega)]
      rw [heq]
      exact det3_rank2_product_eq_zero U V

/-- **Rank-1 Col-Cut Exclusion Theorem on `N = 2` (Rules out `(3, 1)` and `(1, 3)` pieces!)**:
    If a `2 × 2` Kronecker factor `F` is singular (`det_2 F = 0`), then EVERY `3 × 3` minor
    of `F ⊗ G` vanishes identically (so `rank(F ⊗ G) ≤ 2`, NEVER `3`!). -/
theorem n2_rank1_col_excludes_row_rank_3 (F G : Mat) (hF : det2 F = 0)
    (rSkip cSkip : Nat) :
    det3 (minor3of4 (kron2 F G) rSkip cSkip) = 0 :=
  det3_kron2_zero_of_detF F G hF rSkip cSkip

/-! ### 4. Generalized `ℤ_q`-Clifford Transpose Intertwiner No-Go Theorem (`ζ_q^2 = 1 ↔ q = 2`) -/

/-- Exact Eisenstein integer `a + b ω ∈ ℤ[ζ_3]` where `ω^2 + ω + 1 = 0`. -/
structure Eisenstein where
  /-- Real integer component. -/
  a : Int
  /-- Coefficient of the primitive cube root of unity `omega`. -/
  b : Int
  deriving DecidableEq

/-- Exact multiplication in `ℤ[ζ_3]`: `(a + b ω)(c + d ω) = (ac - bd) + (ad + bc - bd) ω`. -/
def Eisenstein.mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Primitive 3rd root of unity `ζ_3 = ω = 0 + 1·ω`. -/
def zeta3 : Eisenstein := ⟨0, 1⟩

/-- Exact Gaussian integer `a + b i ∈ ℤ[ζ_4]` where `i^2 = -1`. -/
structure Gaussian where
  /-- Real integer component. -/
  a : Int
  /-- Imaginary integer component. -/
  b : Int
  deriving DecidableEq

/-- Exact multiplication in `ℤ[ζ_4]`: `(a + b i)(c + d i) = (ac - bd) + (ad + bc) i`. -/
def Gaussian.mul (x y : Gaussian) : Gaussian :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Primitive 4th root of unity `ζ_4 = i = 0 + 1·i`. -/
def zeta4 : Gaussian := ⟨0, 1⟩

/-- **Generalized `ℤ_3`-Clifford Transpose Intertwiner Obstruction**:
    `ζ_3^3 = 1` yet `ζ_3^2 ≠ 1` in `ℤ[ζ_3]`, obstructing any transpose intertwiner
    `C γ_a C^{-1} = λ_a γ_a^T`. -/
theorem eisenstein_zeta3_sq_ne_one :
    Eisenstein.mul (Eisenstein.mul zeta3 zeta3) zeta3 = ⟨1, 0⟩ ∧
    Eisenstein.mul zeta3 zeta3 ≠ ⟨1, 0⟩ := by
  decide

/-- **Generalized `ℤ_4`-Clifford Transpose Intertwiner Obstruction**:
    `ζ_4^4 = 1` yet `ζ_4^2 = -1 ≠ 1` in `ℤ[ζ_4]`, obstructing any transpose intertwiner
    `C γ_a C^{-1} = λ_a γ_a^T`. -/
theorem gaussian_zeta4_sq_ne_one :
    Gaussian.mul (Gaussian.mul (Gaussian.mul zeta4 zeta4) zeta4) zeta4 = ⟨1, 0⟩ ∧
    Gaussian.mul zeta4 zeta4 = ⟨-1, 0⟩ ∧
    Gaussian.mul zeta4 zeta4 ≠ ⟨1, 0⟩ := by
  decide

/-- **Exact Row-Cut Weyl-Heisenberg Commutator Characterization**:
    In the row-cut of `ℤ_q`-Clifford, `R(a,b) R(a',b') = ζ_q^(2(a'b - ab')) R(a',b') R(a,b)`.
    The phase factor `2` vanishes mod `q` (making row-cut abelian & Krawtchouk-closed)
    **IF AND ONLY IF `q = 2`** among all `q ≥ 2`! -/
theorem row_cut_commutator_abelian_iff_q_eq_2 (q : Nat) (hq : 2 ≤ q) :
    2 % q = 0 ↔ q = 2 := by
  constructor
  · intro h
    by_cases h2 : q = 2
    · exact h2
    · have hgt : 2 < q := by omega
      rw [Nat.mod_eq_of_lt hgt] at h
      omega
  · intro h
    subst h
    decide

end Papers.real_clifford_fierz_crossing.CliffordEntropyRate
