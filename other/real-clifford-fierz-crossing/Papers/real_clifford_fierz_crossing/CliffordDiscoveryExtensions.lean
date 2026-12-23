/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.real_clifford_fierz_crossing.CliffordEntropyRate

/-!
# Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions

Module 4: Universal Alpha-Beta Duality, Split Clifford Blade-Square Signature Laws,
Asymmetric `(2, 2m - 1)` Factorization Dominance, and Krawtchouk Orthogonal Involution.

Establishes four universal theorem families purely over Lean `Init`:
  1. **Exact Signed Alpha-Beta Duality and Universal Beta Reconstruction (ALL `m, s, L`)**:
     `cliffordBeta m s L = signPow ((m - L) * (m - L + 1) / 2) * cliffordAlpha m (m - s) L`,
     yielding `∑_{s=0}^{m-L} β(m, s, L) = (-1)^{C(m - L + 1, 2)}` and refuting the naive `+1`
     row-sum conjecture at `m = 1, L = 0`.
  2. **Split Real Clifford `Cl_{m+1,m}(R)` Blade-Square Signature and Frobenius-Schur Excess**:
     `cliffordGradeSqSum m k = choose m (k / 2)` for ALL `m, k`, yielding exact half-grade
     symmetric excess `∑_{k=0}^m cliffordGradeSqSum m k = 2^m` and full-algebra sum `2^(m + 1)`.
  3. **Bi-Graded Asymmetric `(2, 2m - 1)` Factorization and Universal Finite-`m` Dominance**:
     Exact Pascal-2 partial-sum identity and proof that for ALL `m ≥ 2`,
     `4 * maxSymRankProd (m - 1) < maxSymRankProd m`.
  4. **Universal Integer Krawtchouk Reflection, Reciprocity, and Orthogonal Involution**:
     `K_n(L, n - K) = (-1)^L K_n(L, K)`, `C(n, K) K_n(L, K) = C(n, L) K_n(K, L)`, and
     `∑_{K=0}^n K_n(L, K) K_n(K, J) = 2^n δ_{L, J}` for ALL `n, L ≤ n, J ≤ n`.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions

open Papers.real_clifford_fierz_crossing.CliffordGenerators
open Papers.real_clifford_fierz_crossing.CliffordFierzIdentity
open Papers.real_clifford_fierz_crossing.CliffordEntropyRate

/-! ### 1. Exact Signed Alpha-Beta Duality and Universal Beta Reconstruction -/

private theorem nat_even_or_odd (n : Nat) :
    (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

private theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

private theorem sumNat_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = sumNat n f + f n := rfl

/-- Multiplicativity of alternating signs: `(-1)^(a + b) = (-1)^a * (-1)^b`. -/
theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

/-- Self-inversion of alternating signs: `(-1)^a * (-1)^a = 1`. -/
theorem signPow_mul_self (a : Nat) : signPow a * signPow a = 1 := by
  unfold signPow
  split <;> decide

/-- Exact parity-preserving triangular-number addition identity:
    `s(s + 1)/2 + s*j + j(j + 1)/2 = (s + j)(s + j + 1)/2`. -/
theorem triangular_add (s j : Nat) :
    s * (s + 1) / 2 + s * j + j * (j + 1) / 2 = (s + j) * (s + j + 1) / 2 := by
  have heven : ∀ n : Nat, 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    intro n
    have hmod : n * (n + 1) % 2 = 0 := by
      rcases nat_even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        rw [Nat.mul_assoc]
        exact Nat.mul_mod_right 2 _
      · subst hk
        have h1 : (2 * k + 1) * (2 * k + 1 + 1) = ((2 * k + 1) * (k + 1)) * 2 := by
          rw [show 2 * k + 1 + 1 = (k + 1) * 2 by omega, Nat.mul_assoc]
        rw [h1]
        exact Nat.mul_mod_left _ 2
    omega
  have h1 := heven s
  have h2 := heven j
  have h3 := heven (s + j)
  have halg : s * (s + 1) + 2 * (s * j) + j * (j + 1) = (s + j) * (s + j + 1) := by
    have ha : (s + j) * (s + j + 1) = s * (s + j + 1) + j * (s + j + 1) :=
      Nat.add_mul s j (s + j + 1)
    have hb : s * (s + j + 1) = s * (s + 1) + s * j := by
      rw [show s + j + 1 = (s + 1) + j by omega, Nat.mul_add]
    have hc : j * (s + j + 1) = j * s + j * (j + 1) := by
      rw [show s + j + 1 = s + (j + 1) by omega, Nat.mul_add]
    have hd : j * s = s * j := Nat.mul_comm j s
    omega
  omega

/-- Reversing the summation index of `sumInt n f` preserves the sum. -/
theorem sumInt_rev (n : Nat) (f : Nat → Int) :
    sumInt n (fun k => f (n - 1 - k)) = sumInt n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [sumInt_succ_shift m (fun k => f (m + 1 - 1 - k)), sumInt]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have hcongr :
        sumInt m (fun k => f (m + 1 - 1 - (k + 1))) = sumInt m (fun k => f (m - 1 - k)) := by
      refine sumInt_congr m _ _ (fun k hk => ?_)
      have heq : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
      rw [heq]
    rw [hcongr, ih f]
    omega

/-- **Exact Signed Alpha-Beta Duality (ALL `m, s, L`)**:
    For every `s ≤ m` and `L ≤ m - s`,
    `β(m, s, L) = (-1)^{C(m - L + 1, 2)} * α(m, m - s, L)`. -/
theorem cliffordBeta_eq_signPow_mul_cliffordAlpha (m s L : Nat)
    (hs : s ≤ m) (hL : L ≤ m - s) :
    cliffordBeta m s L =
      signPow ((m - L) * (m - L + 1) / 2) * cliffordAlpha m (m - s) L := by
  have h1 : ¬ (s > m ∨ L > m - s) := by omega
  have h2 : ¬ (L > m - s ∨ m - s > m) := by omega
  unfold cliffordBeta cliffordAlpha
  simp only [h1, h2, ↓reduceIte]
  have hms : m - (m - s) = s := by omega
  rw [hms]
  let j := m - s - L
  have hsj : s + j = m - L := by omega
  have htri : s * (s + 1) / 2 + s * j + j * (j + 1) / 2 = (m - L) * (m - L + 1) / 2 := by
    rw [← hsj]; exact triangular_add s j
  have hsign :
      signPow (s * (s + 1) / 2 + s * j) =
        signPow ((m - L) * (m - L + 1) / 2) * signPow (j * (j + 1) / 2) := by
    symm
    rw [← htri, signPow_add, Int.mul_assoc, signPow_mul_self, Int.mul_one]
  dsimp only [j] at hsign
  rw [hsign]
  ac_rfl

/-- **Exact Magnitude Duality (`|β(m, s, L)| = |α(m, m - s, L)|`)** for all `s ≤ m`. -/
theorem cliffordBeta_natAbs_eq_cliffordAlpha_natAbs (m s L : Nat) (hs : s ≤ m) :
    (cliffordBeta m s L).natAbs = (cliffordAlpha m (m - s) L).natAbs := by
  by_cases hL : L ≤ m - s
  · rw [cliffordBeta_eq_signPow_mul_cliffordAlpha m s L hs hL, Int.natAbs_mul, signPow_natAbs,
      Nat.one_mul]
  · have h1 : s > m ∨ L > m - s := Or.inr (by omega)
    have h2 : L > m - s ∨ m - s > m := Or.inl (by omega)
    unfold cliffordBeta cliffordAlpha
    simp [h1, h2]

/-- **Universal Beta Reconstruction Theorem (ALL `m`, ALL `L ≤ m`)**:
    `∑_{s=0}^{m - L} β(m, s, L) = (-1)^{(m - L)(m - L + 1) / 2}`. -/
theorem sum_beta_eq_signPow (m L : Nat) (hL : L ≤ m) :
    sumInt (m - L + 1) (fun s => cliffordBeta m s L) =
      signPow ((m - L) * (m - L + 1) / 2) := by
  have hcongr :
      sumInt (m - L + 1) (fun s => cliffordBeta m s L) =
        sumInt (m - L + 1) (fun s =>
          signPow ((m - L) * (m - L + 1) / 2) * cliffordAlpha m (m - s) L) := by
    refine sumInt_congr (m - L + 1) _ _ (fun s hs => ?_)
    exact cliffordBeta_eq_signPow_mul_cliffordAlpha m s L (by omega) (by omega)
  rw [hcongr, sumInt_mul_left]
  have hrev :
      sumInt (m - L + 1) (fun s => cliffordAlpha m (m - s) L) =
        sumInt (m - L + 1) (fun t => cliffordAlpha m (L + t) L) := by
    rw [← sumInt_rev (m - L + 1) (fun t => cliffordAlpha m (L + t) L)]
    refine sumInt_congr (m - L + 1) _ _ (fun s hs => ?_)
    have heq : L + (m - L + 1 - 1 - s) = m - s := by omega
    rw [heq]
  rw [hrev, sum_alpha_eq_one m L hL, Int.mul_one]

/-- Full-range form of universal beta reconstruction over `0 ≤ s ≤ m`. -/
theorem sum_beta_full_eq_signPow (m L : Nat) (hL : L ≤ m) :
    sumInt (m + 1) (fun s => cliffordBeta m s L) =
      signPow ((m - L) * (m - L + 1) / 2) := by
  have hsplit : ∀ k : Nat, k ≤ L →
      sumInt (m - L + 1 + k) (fun s => cliffordBeta m s L) =
        sumInt (m - L + 1) (fun s => cliffordBeta m s L) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [show m - L + 1 + (r + 1) = (m - L + 1 + r) + 1 by omega, sumInt, ih (by omega)]
      have hzero : cliffordBeta m (m - L + 1 + r) L = 0 := by
        unfold cliffordBeta
        have hgt : m - L + 1 + r > m ∨ L > m - (m - L + 1 + r) := by omega
        simp [hgt]
      rw [hzero, Int.add_zero]
  have heq : m + 1 = m - L + 1 + L := by omega
  rw [heq, hsplit L (Nat.le_refl L), sum_beta_eq_signPow m L hL]

/-- Sharp counterexample refuting the naive `+1` beta-sum conjecture at `m = 1, L = 0`. -/
theorem sum_beta_ne_one_at_m1_L0 :
    sumInt 2 (fun s => cliffordBeta 1 s 0) = -1 ∧
      sumInt 2 (fun s => cliffordBeta 1 s 0) ≠ 1 := by
  decide

/-! ### 2. Split Real Clifford `Cl_{m+1,m}(R)` Blade-Square Signature & Frobenius-Schur Excess -/

/-- Symmetric alternating Vandermonde convolution `∑_{b=0}^k (-1)^b C(m, b) C(m, k - b)`,
    equal to the `x^k` coefficient of `(1 - x^2)^m`. -/
def altVandermondeSym (m k : Nat) : Int :=
  sumInt (k + 1) (fun b => signPow b * ((choose m b * choose m (k - b) : Nat) : Int))

/-- Split alternating Vandermonde convolution `∑_{b=0}^k (-1)^b C(m, b) C(m + 1, k - b)`,
    equal to the `x^k` coefficient of `(1 - x)^m (1 + x)^{m + 1}`. -/
def altVandermondeSplit (m k : Nat) : Int :=
  sumInt (k + 1) (fun b => signPow b * ((choose m b * choose (m + 1) (k - b) : Nat) : Int))

/-- Exact signed sum of blade squares over all grade-`k` basis blades of `Cl_{m+1,m}(R)`:
    each `k`-blade with `b` negative-square generators squares to `(-1)^{k(k-1)/2 + b} I`. -/
def cliffordGradeSqSum (m k : Nat) : Int :=
  sumInt (k + 1) (fun b =>
    signPow (k * (k - 1) / 2 + b) * ((choose m b * choose (m + 1) (k - b) : Nat) : Int))

private theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun k => - f k) = - sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih]
    omega

/-- Vanishing of odd-degree coefficients of `(1 - x^2)^m`. -/
theorem altVandermondeSym_odd (m j : Nat) : altVandermondeSym m (2 * j + 1) = 0 := by
  unfold altVandermondeSym
  have hrev := sumInt_rev (2 * j + 1 + 1)
    (fun b => signPow b * ((choose m b * choose m (2 * j + 1 - b) : Nat) : Int))
  have hneg :
      sumInt (2 * j + 1 + 1)
        (fun b =>
          signPow (2 * j + 1 + 1 - 1 - b) *
            ((choose m (2 * j + 1 + 1 - 1 - b) *
              choose m (2 * j + 1 - (2 * j + 1 + 1 - 1 - b)) : Nat) : Int)) =
      - sumInt (2 * j + 1 + 1)
          (fun b => signPow b * ((choose m b * choose m (2 * j + 1 - b) : Nat) : Int)) := by
    rw [← sumInt_neg]
    refine sumInt_congr (2 * j + 1 + 1) _ _ (fun b hb => ?_)
    have hsub1 : 2 * j + 1 + 1 - 1 - b = 2 * j + 1 - b := by omega
    have hsub2 : 2 * j + 1 - (2 * j + 1 - b) = b := by omega
    rw [hsub1, hsub2, Nat.mul_comm (choose m (2 * j + 1 - b)) (choose m b)]
    have hs : signPow (2 * j + 1 - b) = - signPow b := by
      unfold signPow
      by_cases hbe : b % 2 = 0
      · have h1 : (2 * j + 1 - b) % 2 ≠ 0 := by omega
        simp [hbe, h1]
      · have h1 : (2 * j + 1 - b) % 2 = 0 := by omega
        simp [hbe, h1]
    rw [hs, Int.neg_mul]
  rw [hneg] at hrev
  omega

/-- Pascal step-up relation linking `altVandermondeSplit` to `altVandermondeSym`. -/
theorem altVandermondeSplit_succ (m k : Nat) :
    altVandermondeSplit m (k + 1) = altVandermondeSym m (k + 1) + altVandermondeSym m k := by
  unfold altVandermondeSplit altVandermondeSym
  rw [sumInt_succ (k + 1), sumInt_succ (k + 1)]
  have hlast1 :
      signPow (k + 1) * ((choose m (k + 1) * choose (m + 1) (k + 1 - (k + 1)) : Nat) : Int) =
      signPow (k + 1) * ((choose m (k + 1) * choose m (k + 1 - (k + 1)) : Nat) : Int) := by
    simp [choose_zero_right]
  rw [hlast1]
  have hmid :
      sumInt (k + 1)
        (fun b => signPow b * ((choose m b * choose (m + 1) (k + 1 - b) : Nat) : Int)) =
      sumInt (k + 1) (fun b => signPow b * ((choose m b * choose m (k + 1 - b) : Nat) : Int)) +
      sumInt (k + 1) (fun b => signPow b * ((choose m b * choose m (k - b) : Nat) : Int)) := by
    rw [← sumInt_add]
    refine sumInt_congr (k + 1) _ _ (fun b hb => ?_)
    have hsub : k + 1 - b = (k - b) + 1 := by omega
    rw [hsub, choose_succ_succ, Nat.mul_add, Int.natCast_add, Int.mul_add]
    omega
  rw [hmid]
  omega

/-- Exact two-step Pascal recurrence for `(1 - x^2)^{m+1} = (1 - x^2)(1 - x^2)^m`. -/
theorem altVandermondeSym_step (m k : Nat) :
    altVandermondeSym (m + 1) (k + 2) =
      altVandermondeSym m (k + 2) - altVandermondeSym m k := by
  have hL :
      sumInt (k + 2 + 1)
        (fun b => signPow b * ((choose (m + 1) b * choose (m + 1) (k + 2 - b) : Nat) : Int)) =
      ((choose (m + 1) (k + 2) : Nat) : Int) +
      sumInt (k + 2)
        (fun b =>
          signPow (b + 1) *
            ((choose (m + 1) (b + 1) * choose (m + 1) (k + 1 - b) : Nat) : Int)) := by
    rw [sumInt_succ_shift (k + 2)]
    simp only [signPow, Nat.zero_mod, ↓reduceIte, choose_zero_right, Nat.one_mul, Nat.sub_zero,
      Int.one_mul]
    congr 1
    refine sumInt_congr (k + 2) _ _ (fun b _ => ?_)
    have hs : k + 2 - (b + 1) = k + 1 - b := by omega
    rw [hs]
  have hSplit1 :
      sumInt (k + 2)
        (fun b =>
          signPow (b + 1) *
            ((choose (m + 1) (b + 1) * choose (m + 1) (k + 1 - b) : Nat) : Int)) =
      sumInt (k + 2)
        (fun b => signPow (b + 1) * ((choose m b * choose (m + 1) (k + 1 - b) : Nat) : Int)) +
      sumInt (k + 2)
        (fun b =>
          signPow (b + 1) * ((choose m (b + 1) * choose (m + 1) (k + 1 - b) : Nat) : Int)) := by
    rw [← sumInt_add]
    refine sumInt_congr (k + 2) _ _ (fun b _ => ?_)
    rw [choose_succ_succ, Nat.add_mul, Int.natCast_add, Int.mul_add]
  have hA :
      sumInt (k + 2)
        (fun b => signPow (b + 1) * ((choose m b * choose (m + 1) (k + 1 - b) : Nat) : Int)) =
      - sumInt (k + 2)
          (fun b => signPow b * ((choose m b * choose (m + 1) (k + 1 - b) : Nat) : Int)) := by
    rw [← sumInt_neg]
    refine sumInt_congr (k + 2) _ _ (fun b _ => ?_)
    rw [signPow_succ, Int.neg_mul]
  have hB :
      ((choose (m + 1) (k + 2) : Nat) : Int) +
      sumInt (k + 2)
        (fun b => signPow (b + 1) * ((choose m (b + 1) * choose (m + 1) (k + 1 - b) : Nat) : Int)) =
      sumInt (k + 2 + 1)
        (fun b => signPow b * ((choose m b * choose (m + 1) (k + 2 - b) : Nat) : Int)) := by
    rw [sumInt_succ_shift (k + 2)]
    simp only [signPow, Nat.zero_mod, ↓reduceIte, choose_zero_right, Nat.one_mul, Nat.sub_zero,
      Int.one_mul]
    congr 1
    refine sumInt_congr (k + 2) _ _ (fun b _ => ?_)
    have hs : k + 2 - (b + 1) = k + 1 - b := by omega
    rw [hs]
  have hMain :
      altVandermondeSym (m + 1) (k + 2) =
      altVandermondeSplit m (k + 2) - altVandermondeSplit m (k + 1) := by
    unfold altVandermondeSym altVandermondeSplit
    rw [hL, hSplit1, hA]
    have hk2 : k + 1 + 1 = k + 2 := rfl
    rw [hk2]
    omega
  rw [hMain, altVandermondeSplit_succ m (k + 1), altVandermondeSplit_succ m k]
  have hk2 : k + 1 + 1 = k + 2 := rfl
  rw [hk2]
  omega

/-- Exact closed form for even coefficients of `(1 - x^2)^m`:
    `altVandermondeSym m (2 * j) = (-1)^j * C(m, j)`. -/
theorem altVandermondeSym_even (m j : Nat) :
    altVandermondeSym m (2 * j) = signPow j * ((choose m j : Nat) : Int) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j' =>
      unfold altVandermondeSym
      have hz :
          sumInt (2 * (j' + 1) + 1)
            (fun b =>
              signPow b * ((choose 0 b * choose 0 (2 * (j' + 1) - b) : Nat) : Int)) = 0 := by
        rw [sumInt_congr (2 * (j' + 1) + 1) _ (fun _ => 0) (fun b hb => ?_), sumInt_zero]
        by_cases hb0 : b = 0
        · subst hb0
          rw [choose_eq_zero_of_lt (by omega : 0 < 2 * (j' + 1) - 0)]
          simp
        · rw [choose_eq_zero_of_lt (by omega : 0 < b)]
          simp
      rw [hz, choose_eq_zero_of_lt (by omega : 0 < j' + 1)]
      simp
  | succ m' ih =>
    cases j with
    | zero =>
      simp [altVandermondeSym, sumInt, signPow, choose_zero_right]
    | succ j' =>
      have h2 : 2 * (j' + 1) = 2 * j' + 2 := by omega
      rw [h2, altVandermondeSym_step m' (2 * j'), ← h2, ih (j' + 1), ih j']
      rw [choose_succ_succ, Int.natCast_add, Int.mul_add, signPow_succ, Int.neg_mul, Int.neg_mul]
      omega

/-- Exact closed form for `altVandermondeSplit m k = (-1)^(k/2) * C(m, k/2)`. -/
theorem altVandermondeSplit_eq (m k : Nat) :
    altVandermondeSplit m k = signPow (k / 2) * ((choose m (k / 2) : Nat) : Int) := by
  cases k with
  | zero =>
    simp [altVandermondeSplit, sumInt, signPow, choose_zero_right]
  | succ k' =>
    rw [altVandermondeSplit_succ]
    rcases nat_even_or_odd (k' + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj2 : k' + 1 = 2 * j := by omega
      have hj1 : k' = 2 * (j - 1) + 1 := by omega
      have hdiv : (k' + 1) / 2 = j := by omega
      rw [hdiv, hj2, hj1, altVandermondeSym_even, altVandermondeSym_odd, Int.add_zero]
    · have hj2 : k' + 1 = 2 * j + 1 := by omega
      have hj1 : k' = 2 * j := by omega
      have hdiv : (k' + 1) / 2 = j := by omega
      rw [hdiv, hj2, hj1, altVandermondeSym_odd, altVandermondeSym_even, Int.zero_add]

/-- Parity identity `k * (k - 1) / 2 ≡ k / 2 (mod 2)` for all `k : Nat`. -/
theorem signPow_blade_tri_eq_half (k : Nat) :
    signPow (k * (k - 1) / 2) = signPow (k / 2) := by
  rcases nat_even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · cases j with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ r =>
      have hk : k = 2 * (r + 1) := by omega
      subst hk
      have h1 : 2 * (r + 1) * (2 * (r + 1) - 1) / 2 = (r + 1) * (2 * r + 1) := by
        have ha : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        rw [ha, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      have h2 : 2 * (r + 1) / 2 = r + 1 := by omega
      rw [h1, h2]
      unfold signPow
      have hmod : ((r + 1) * (2 * r + 1)) % 2 = (r + 1) % 2 := by
        rw [Nat.mul_mod]
        have ho : (2 * r + 1) % 2 = 1 := by omega
        rw [ho, Nat.mul_one, Nat.mod_mod]
      rw [hmod]
  · have hk : k = 2 * j + 1 := by omega
    subst hk
    have h1 : (2 * j + 1) * (2 * j + 1 - 1) / 2 = (2 * j + 1) * j := by
      have ha : 2 * j + 1 - 1 = j * 2 := by omega
      rw [ha, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
    have h2 : (2 * j + 1) / 2 = j := by omega
    rw [h1, h2]
    unfold signPow
    have hmod : ((2 * j + 1) * j) % 2 = j % 2 := by
      rw [Nat.mul_mod]
      have ho : (2 * j + 1) % 2 = 1 := by omega
      rw [ho, Nat.one_mul, Nat.mod_mod]
    rw [hmod]

/-- **Universal Split Clifford `Cl_{m+1,m}(R)` Blade-Square Signature Theorem (ALL `m, k`)**:
    The signed sum of squares over all grade-`k` basis blades equals `+C(m, ⌊k/2⌋)`
    (strictly positive for every `k ≤ 2m + 1`, refuting any alternating-sign behavior). -/
theorem cliffordGradeSqSum_eq_choose (m k : Nat) :
    cliffordGradeSqSum m k = ((choose m (k / 2) : Nat) : Int) := by
  unfold cliffordGradeSqSum
  have hpull :
      sumInt (k + 1)
        (fun b =>
          signPow (k * (k - 1) / 2 + b) * ((choose m b * choose (m + 1) (k - b) : Nat) : Int)) =
      signPow (k * (k - 1) / 2) * altVandermondeSplit m k := by
    unfold altVandermondeSplit
    rw [← sumInt_mul_left]
    refine sumInt_congr (k + 1) _ _ (fun b _ => ?_)
    rw [signPow_add, Int.mul_assoc]
  rw [hpull, altVandermondeSplit_eq, signPow_blade_tri_eq_half, ← Int.mul_assoc,
    signPow_mul_self, Int.one_mul]

/-- Positivity of `choose m j` for `j ≤ m`. -/
theorem choose_pos_of_le (m j : Nat) (hj : j ≤ m) : 0 < choose m j := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; decide
  | succ r ih =>
    cases j with
    | zero => rw [choose_zero_right]; omega
    | succ j' =>
      rw [choose_succ_succ]
      have h1 := ih j' (by omega)
      omega

/-- Every grade `k ≤ 2m + 1` of `Cl_{m+1,m}(R)` has strictly positive blade-square signature sum. -/
theorem cliffordGradeSqSum_pos (m k : Nat) (hk : k ≤ 2 * m + 1) :
    0 < cliffordGradeSqSum m k := by
  rw [cliffordGradeSqSum_eq_choose]
  have hpos := choose_pos_of_le m (k / 2) (by omega)
  omega

/-- Binomial symmetry `C(m, m - j) = C(m, j)` for all `j ≤ m`. -/
theorem choose_symm (m j : Nat) (hj : j ≤ m) : choose m (m - j) = choose m j := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ r ih =>
    cases j with
    | zero =>
      simp [choose_zero_right, choose_self]
    | succ j' =>
      by_cases hlast : j' = r
      · subst hlast
        simp [choose_zero_right, choose_self]
      · have hsub : r + 1 - (j' + 1) = (r - (j' + 1)) + 1 := by omega
        rw [hsub, choose_succ_succ, choose_succ_succ]
        have h1 := ih (j' + 1) (by omega)
        have h2 := ih j' (by omega)
        have heq : r - (j' + 1) + 1 = r - j' := by omega
        rw [heq, h1, h2]
        omega

/-- Helper sum of all binomial coefficients `∑_{j=0}^m C(m, j) = 2^m`. -/
theorem sumNat_choose_eq_two_pow (m : Nat) :
    sumNat (m + 1) (fun j => choose m j) = 2 ^ m := by
  have h := binomial_theorem_nat 1 1 m
  have h2 : (1 + 1 : Nat) ^ m = 2 ^ m := rfl
  rw [h2] at h
  rw [h]
  refine sumNat_congr (m + 1) _ _ (fun k _ => ?_)
  simp

/-- Helper casting `sumNat` into `sumInt`. -/
theorem sumInt_ofNat (n : Nat) (f : Nat → Nat) :
    sumInt n (fun k => ((f k : Nat) : Int)) = ((sumNat n f : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, sumNat, ih, Int.natCast_add]

/-- **Full-Algebra Signature Sum Theorem (ALL `m`)**:
    Summing blade squares across all `2^(2m+1)` blades of `Cl_{m+1,m}(R)` equals `2^(m + 1)`. -/
theorem clifford_full_algebra_signature_sum (m : Nat) :
    sumInt (2 * m + 2) (fun k => cliffordGradeSqSum m k) = ((2 ^ (m + 1) : Nat) : Int) := by
  have hcongr :
      sumInt (2 * m + 2) (fun k => cliffordGradeSqSum m k) =
        sumInt ((m + 1) * 2) (fun k => ((choose m (k / 2) : Nat) : Int)) := by
    have hlen : 2 * m + 2 = (m + 1) * 2 := by omega
    rw [hlen]
    exact sumInt_congr ((m + 1) * 2) _ _ (fun k _ => cliffordGradeSqSum_eq_choose m k)
  rw [hcongr, sumInt_double]
  have hpair :
      sumInt (m + 1)
        (fun k =>
          ((choose m ((k * 2) / 2) : Nat) : Int) + ((choose m ((k * 2 + 1) / 2) : Nat) : Int)) =
      2 * sumInt (m + 1) (fun k => ((choose m k : Nat) : Int)) := by
    rw [← sumInt_mul_left]
    refine sumInt_congr (m + 1) _ _ (fun k _ => ?_)
    have h1 : (k * 2) / 2 = k := by omega
    have h2 : (k * 2 + 1) / 2 = k := by omega
    rw [h1, h2]
    omega
  rw [hpair, sumInt_ofNat, sumNat_choose_eq_two_pow, Nat.pow_succ, Int.natCast_mul]
  change 2 * ((2 ^ m : Nat) : Int) = ((2 ^ m : Nat) : Int) * 2
  exact Int.mul_comm _ _

/-- **Frobenius-Schur Half-Grade Symmetric Excess Theorem (ALL `m`)**:
    Over the `4^m` low-grade basis blades (`0 ≤ k ≤ m`, isomorphic to `M_{2^m}(R)`),
    the signed blade-square sum equals `2^m = dim Sym(2^m) - dim Skew(2^m)`. -/
theorem clifford_half_grade_frobenius_schur_excess (m : Nat) :
    sumInt (m + 1) (fun k => cliffordGradeSqSum m k) = ((2 ^ m : Nat) : Int) := by
  have hcongr :
      sumInt (m + 1) (fun k => cliffordGradeSqSum m k) =
        ((sumNat (m + 1) (fun k => choose m (k / 2)) : Nat) : Int) := by
    rw [← sumInt_ofNat]
    exact sumInt_congr (m + 1) _ _ (fun k _ => cliffordGradeSqSum_eq_choose m k)
  rw [hcongr]
  congr 1
  have hdouble : 2 * sumNat (m + 1) (fun k => choose m (k / 2)) = 2 * 2 ^ m := by
    rcases nat_even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : m = 2 * r := by omega
      subst hm
      have hstep :
          sumNat (2 * r + 1) (fun k => choose (2 * r) (k / 2)) =
            2 * sumNat r (fun j => choose (2 * r) j) + choose (2 * r) r := by
        rw [sumNat]
        have hlast : (2 * r) / 2 = r := by omega
        rw [hlast]
        have hd :
            sumNat (2 * r) (fun k => choose (2 * r) (k / 2)) =
              2 * sumNat r (fun j => choose (2 * r) j) := by
          have hi :
              sumInt (r * 2) (fun k => ((choose (2 * r) (k / 2) : Nat) : Int)) =
                2 * sumInt r (fun j => ((choose (2 * r) j : Nat) : Int)) := by
            rw [sumInt_double, ← sumInt_mul_left]
            refine sumInt_congr r _ _ (fun j _ => ?_)
            have h1 : (j * 2) / 2 = j := by omega
            have h2 : (j * 2 + 1) / 2 = j := by omega
            rw [h1, h2]; omega
          rw [show r * 2 = 2 * r by omega, sumInt_ofNat, sumInt_ofNat] at hi
          have hcast : ((2 * sumNat r (fun j => choose (2 * r) j) : Nat) : Int) =
              2 * ((sumNat r (fun j => choose (2 * r) j) : Nat) : Int) := by
            rw [Int.natCast_mul]; rfl
          rw [← hcast] at hi
          exact Int.ofNat.inj hi
        rw [hd]
      have hfull := sumNat_choose_eq_two_pow (2 * r)
      have hsplitFull :
          sumNat (2 * r + 1) (fun j => choose (2 * r) j) =
            sumNat r (fun j => choose (2 * r) j) + choose (2 * r) r +
              sumNat r (fun j => choose (2 * r) (r + 1 + j)) := by
        have hadd : ∀ a b : Nat, ∀ g : Nat → Nat,
            sumNat (a + b) g = sumNat a g + sumNat b (fun i => g (a + i)) := by
          intro a b g
          induction b with
          | zero => simp [sumNat]
          | succ t iht =>
            rw [show a + (t + 1) = (a + t) + 1 by omega, sumNat, sumNat, iht]
            omega
        rw [show 2 * r + 1 = (r + 1) + r by omega, hadd (r + 1) r, sumNat]
      have htail :
          sumNat r (fun j => choose (2 * r) (r + 1 + j)) =
            sumNat r (fun j => choose (2 * r) j) := by
        have hi := sumInt_rev r (fun j => ((choose (2 * r) j : Nat) : Int))
        rw [sumInt_ofNat, sumInt_ofNat] at hi
        have h1 :
            sumNat r (fun j => choose (2 * r) (r + 1 + j)) =
              sumNat r (fun j => choose (2 * r) (r - 1 - j)) := by
          refine sumNat_congr r _ _ (fun j hj => ?_)
          have heq : 2 * r - (r - 1 - j) = r + 1 + j := by omega
          rw [← heq, choose_symm (2 * r) (r - 1 - j) (by omega)]
        rw [h1]
        exact Int.ofNat.inj hi
      rw [htail] at hsplitFull
      omega
    · have hm : m = 2 * r + 1 := by omega
      subst hm
      have hstep :
          sumNat (2 * r + 1 + 1) (fun k => choose (2 * r + 1) (k / 2)) =
            2 * sumNat (r + 1) (fun j => choose (2 * r + 1) j) := by
        have hi :
            sumInt ((r + 1) * 2) (fun k => ((choose (2 * r + 1) (k / 2) : Nat) : Int)) =
              2 * sumInt (r + 1) (fun j => ((choose (2 * r + 1) j : Nat) : Int)) := by
          rw [sumInt_double, ← sumInt_mul_left]
          refine sumInt_congr (r + 1) _ _ (fun j _ => ?_)
          have h1 : (j * 2) / 2 = j := by omega
          have h2 : (j * 2 + 1) / 2 = j := by omega
          rw [h1, h2]; omega
        rw [show (r + 1) * 2 = 2 * r + 1 + 1 by omega, sumInt_ofNat, sumInt_ofNat] at hi
        have hcast : ((2 * sumNat (r + 1) (fun j => choose (2 * r + 1) j) : Nat) : Int) =
            2 * ((sumNat (r + 1) (fun j => choose (2 * r + 1) j) : Nat) : Int) := by
          rw [Int.natCast_mul]; rfl
        rw [← hcast] at hi
        exact Int.ofNat.inj hi
      have hfull := sumNat_choose_eq_two_pow (2 * r + 1)
      have hadd : ∀ a b : Nat, ∀ g : Nat → Nat,
          sumNat (a + b) g = sumNat a g + sumNat b (fun i => g (a + i)) := by
        intro a b g
        induction b with
        | zero => simp [sumNat]
        | succ t iht =>
          rw [show a + (t + 1) = (a + t) + 1 by omega, sumNat, sumNat, iht]
          omega
      have hsplitFull :
          sumNat (2 * r + 1 + 1) (fun j => choose (2 * r + 1) j) =
            sumNat (r + 1) (fun j => choose (2 * r + 1) j) +
              sumNat (r + 1) (fun j => choose (2 * r + 1) (r + 1 + j)) := by
        rw [show 2 * r + 1 + 1 = (r + 1) + (r + 1) by omega, hadd (r + 1) (r + 1)]
      have htail :
          sumNat (r + 1) (fun j => choose (2 * r + 1) (r + 1 + j)) =
            sumNat (r + 1) (fun j => choose (2 * r + 1) j) := by
        have hi := sumInt_rev (r + 1) (fun j => ((choose (2 * r + 1) j : Nat) : Int))
        rw [sumInt_ofNat, sumInt_ofNat] at hi
        have h1 :
            sumNat (r + 1) (fun j => choose (2 * r + 1) (r + 1 + j)) =
              sumNat (r + 1) (fun j => choose (2 * r + 1) (r + 1 - 1 - j)) := by
          refine sumNat_congr (r + 1) _ _ (fun j hj => ?_)
          have heq : 2 * r + 1 - (r + 1 - 1 - j) = r + 1 + j := by omega
          rw [← heq, choose_symm (2 * r + 1) (r + 1 - 1 - j) (by omega)]
        rw [h1]
        exact Int.ofNat.inj hi
      rw [htail] at hsplitFull
      omega
  omega

/-! ### 3. Bi-Graded Asymmetric `(2, 2m - 1)` Factorization & Finite-`m` Strict Dominance -/

/-- Exact 1-step Pascal partial-sum identity:
    `sumBinom (n + 1) (t + 1) = 2 * sumBinom n t + choose n (t + 1)`. -/
theorem sumBinom_step1_identity (n t : Nat) :
    sumBinom (n + 1) (t + 1) = 2 * sumBinom n t + choose n (t + 1) := by
  unfold sumBinom
  induction t with
  | zero =>
    simp [sumNat, choose_zero_right, choose_succ_succ]
    omega
  | succ k ih =>
    rw [sumNat_succ (k + 2), ih, sumNat_succ (k + 1), choose_succ_succ]
    omega

/-- Exact 2-step Pascal partial-sum identity:
    `sumBinom (n + 2) (t + 1) + choose n t = 4 * sumBinom n t + choose n (t + 1)`. -/
theorem sumBinom_step2_identity (n t : Nat) :
    sumBinom (n + 2) (t + 1) + choose n t = 4 * sumBinom n t + choose n (t + 1) := by
  rw [sumBinom_step1_identity (n + 1) t]
  cases t with
  | zero =>
    simp [sumBinom, sumNat, choose_zero_right, choose_succ_succ]
    omega
  | succ k =>
    rw [sumBinom_step1_identity n k, choose_succ_succ]
    have hstep : sumBinom n (k + 1) = sumBinom n k + choose n (k + 1) := by
      simp [sumBinom, sumNat]
    rw [hstep]
    omega

/-- Strict central-binomial ascent: `C(n, t) < C(n, t + 1)` whenever `2 * t + 1 < n`. -/
theorem choose_lt_succ_of_two_mul_lt (n t : Nat) (h : 2 * t + 1 < n) :
    choose n t < choose n (t + 1) := by
  have habs : choose n (t + 1) * (t + 1) = choose n t * (n - t) := by
    have h1 := choose_mul_succ_right n t
    have h2 := choose_mul_sub_right n t (by omega)
    have h3 : choose n (t + 1) * (t + 1) * (n + 1) = choose n t * (n - t) * (n + 1) := by
      have ha : choose (n + 1) (t + 1) * (t + 1) = (n + 1) * choose n t := h1
      have hb : choose (n + 1) t * (n + 1 - t) = (n + 1) * choose n t := h2
      have hsucc : choose (n + 1) (t + 1) = choose n t + choose n (t + 1) := rfl
      rw [hsucc, Nat.add_mul] at ha
      have hmul : choose n (t + 1) * (t + 1) = (n - t) * choose n t := by
        have hstep : choose n t * (t + 1) + choose n (t + 1) * (t + 1) =
            (n + 1) * choose n t := ha
        have heq : (n + 1) * choose n t = choose n t * (t + 1) + (n - t) * choose n t := by
          rw [Nat.mul_comm (choose n t) (t + 1), ← Nat.add_mul]
          congr 1; omega
        omega
      rw [hmul, Nat.mul_comm (n - t) (choose n t)]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) h3
  have hpos := choose_pos_of_le n t (by omega)
  have hlt : choose n t * (t + 1) < choose n t * (n - t) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Strict 2-step partial-sum quadruple bound: `4 * sumBinom n t < sumBinom (n + 2) (t + 1)`
    whenever `2 * t + 1 < n`. -/
theorem sumBinom_step2_gt_four_mul (n t : Nat) (h : 2 * t + 1 < n) :
    4 * sumBinom n t < sumBinom (n + 2) (t + 1) := by
  have hid := sumBinom_step2_identity n t
  have hlt := choose_lt_succ_of_two_mul_lt n t h
  omega

/-- Monotonicity of `choose` in the upper argument `n`. -/
theorem choose_le_choose_succ (n k : Nat) : choose n k ≤ choose (n + 1) k := by
  cases k with
  | zero => simp [choose_zero_right]
  | succ k' =>
    rw [choose_succ_succ]
    omega

/-- Monotonicity of `sumBinom` in `n`. -/
theorem sumBinom_le_step2 (n t : Nat) : sumBinom n t ≤ sumBinom (n + 2) t := by
  unfold sumBinom
  refine sumNat_le_sumNat (t + 1) _ _ (fun k _ => ?_)
  exact Nat.le_trans (choose_le_choose_succ n k) (choose_le_choose_succ (n + 1) k)

/-- Piece rank product for the bi-graded asymmetric `(2, 2m - 1)` split `Cl_3 ⊗ Cl_{2m-1}`. -/
def asym2PieceProd (m s1 s2 : Nat) : Nat :=
  (cliffordRowRank 1 s1 * cliffordRowRank (m - 1) s2) *
    (cliffordColRank 1 s1 * cliffordColRank (m - 1) s2)

/-- Exact `(2, 2m - 1)` piece rank product factorization:
    `asym2PieceProd m s1 s2 = 4 * (cliffordRowRank (m - 1) s2 * cliffordColRank (m - 1) s2)`. -/
theorem asym2_piece_rank_prod_eq_four_mul (m s1 s2 : Nat) (hs1 : s1 ≤ 1) :
    asym2PieceProd m s1 s2 =
      4 * (cliffordRowRank (m - 1) s2 * cliffordColRank (m - 1) s2) := by
  have h1 : cliffordRowRank 1 s1 * cliffordColRank 1 s1 = 4 := by
    rcases (show s1 = 0 ∨ s1 = 1 by omega) with rfl | rfl <;> decide
  unfold asym2PieceProd
  calc
    (cliffordRowRank 1 s1 * cliffordRowRank (m - 1) s2) *
        (cliffordColRank 1 s1 * cliffordColRank (m - 1) s2)
      = (cliffordRowRank 1 s1 * cliffordColRank 1 s1) *
          (cliffordRowRank (m - 1) s2 * cliffordColRank (m - 1) s2) := by ac_rfl
    _ = 4 * (cliffordRowRank (m - 1) s2 * cliffordColRank (m - 1) s2) := by rw [h1]

/-- Maximum symmetric piece rank product over all `0 ≤ s ≤ k`. -/
def maxSymRankProdUpTo (m : Nat) : Nat → Nat
  | 0 => cliffordRowRank m 0 * cliffordColRank m 0
  | k + 1 =>
      Nat.max (maxSymRankProdUpTo m k) (cliffordRowRank m (k + 1) * cliffordColRank m (k + 1))

/-- Maximum symmetric Clifford-Fierz piece rank product `max_{0 ≤ s ≤ m} r_s * c_s`. -/
def maxSymRankProd (m : Nat) : Nat :=
  maxSymRankProdUpTo m m

private theorem le_maxSymRankProdUpTo (m k s : Nat) (hs : s ≤ k) :
    cliffordRowRank m s * cliffordColRank m s ≤ maxSymRankProdUpTo m k := by
  induction k with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; exact Nat.le_refl _
  | succ r ih =>
    simp only [maxSymRankProdUpTo]
    by_cases hsr : s ≤ r
    · exact Nat.le_trans (ih hsr) (Nat.le_max_left _ _)
    · have hse : s = r + 1 := by omega
      subst hse
      exact Nat.le_max_right _ _

/-- **Universal Strict Pointwise Dominance of Asymmetric `(2, 2m - 1)` Split (ALL `m ≥ 2`)**:
    For every `m ≥ 2` and every `s ≤ m - 1`, there exists `s' ∈ {s, s + 1}` with
    `4 * r_{m-1, s} * c_{m-1, s} < r_{m, s'} * c_{m, s'}`. -/
theorem asym2_strictly_beats_sym_pointwise (m s : Nat) (hm : 2 ≤ m) (hs : s ≤ m - 1) :
    ∃ s' : Nat, s' ≤ m ∧
      4 * (cliffordRowRank (m - 1) s * cliffordColRank (m - 1) s) <
        cliffordRowRank m s' * cliffordColRank m s' := by
  have hm2 : 2 * m + 1 = (2 * (m - 1) + 1) + 2 := by omega
  have hrpos : 0 < cliffordRowRank (m - 1) s := by
    unfold cliffordRowRank sumBinom
    have h0 := sumNat_term_le (m - 1 - s + 1) 0 (by omega) (fun k => choose (2 * (m - 1) + 1) k)
    rw [choose_zero_right] at h0; omega
  have hcpos : 0 < cliffordColRank (m - 1) s := by
    unfold cliffordColRank sumBinom
    have h0 := sumNat_term_le (s + 1) 0 (by omega) (fun k => choose (2 * (m - 1) + 1) k)
    rw [choose_zero_right] at h0; omega
  by_cases hhalf : 2 * s + 1 < 2 * (m - 1) + 1
  · refine ⟨s + 1, by omega, ?_⟩
    have hc : 4 * cliffordColRank (m - 1) s < cliffordColRank m (s + 1) := by
      unfold cliffordColRank
      rw [hm2]
      exact sumBinom_step2_gt_four_mul (2 * (m - 1) + 1) s hhalf
    have hr : cliffordRowRank (m - 1) s ≤ cliffordRowRank m (s + 1) := by
      unfold cliffordRowRank
      rw [hm2, show m - (s + 1) = m - 1 - s by omega]
      exact sumBinom_le_step2 (2 * (m - 1) + 1) (m - 1 - s)
    calc
      4 * (cliffordRowRank (m - 1) s * cliffordColRank (m - 1) s)
        = cliffordRowRank (m - 1) s * (4 * cliffordColRank (m - 1) s) := by ac_rfl
      _ < cliffordRowRank (m - 1) s * cliffordColRank m (s + 1) :=
          Nat.mul_lt_mul_of_pos_left hc hrpos
      _ ≤ cliffordRowRank m (s + 1) * cliffordColRank m (s + 1) :=
          Nat.mul_le_mul_right _ hr
  · refine ⟨s, by omega, ?_⟩
    have hlow : 2 * (m - 1 - s) + 1 < 2 * (m - 1) + 1 := by omega
    have hr : 4 * cliffordRowRank (m - 1) s < cliffordRowRank m s := by
      unfold cliffordRowRank
      rw [hm2, show m - s = (m - 1 - s) + 1 by omega]
      exact sumBinom_step2_gt_four_mul (2 * (m - 1) + 1) (m - 1 - s) hlow
    have hc : cliffordColRank (m - 1) s ≤ cliffordColRank m s := by
      unfold cliffordColRank
      rw [hm2]
      exact sumBinom_le_step2 (2 * (m - 1) + 1) s
    calc
      4 * (cliffordRowRank (m - 1) s * cliffordColRank (m - 1) s)
        = (4 * cliffordRowRank (m - 1) s) * cliffordColRank (m - 1) s := by ac_rfl
      _ < cliffordRowRank m s * cliffordColRank (m - 1) s :=
          Nat.mul_lt_mul_of_pos_right hr hcpos
      _ ≤ cliffordRowRank m s * cliffordColRank m s :=
          Nat.mul_le_mul_left _ hc

/-- **Universal Asymmetric `(2, 2m - 1)` Finite-`m` Strict Dominance Theorem (ALL `m ≥ 2`)**:
    `4 * maxSymRankProd (m - 1) < maxSymRankProd m` for every `m ≥ 2`. -/
theorem four_mul_maxSymRankProd_lt (m : Nat) (hm : 2 ≤ m) :
    4 * maxSymRankProd (m - 1) < maxSymRankProd m := by
  have h1 : ∀ s, s ≤ m - 1 →
      4 * (cliffordRowRank (m - 1) s * cliffordColRank (m - 1) s) < maxSymRankProd m := by
    intro s hs
    obtain ⟨s', hs', hlt⟩ := asym2_strictly_beats_sym_pointwise m s hm hs
    exact Nat.lt_of_lt_of_le hlt (le_maxSymRankProdUpTo m m s' hs')
  have haux : ∀ k, k ≤ m - 1 → 4 * maxSymRankProdUpTo (m - 1) k < maxSymRankProd m := by
    intro k hk
    induction k with
    | zero => exact h1 0 (Nat.zero_le _)
    | succ r ih =>
      simp only [maxSymRankProdUpTo]
      have ha := ih (by omega)
      have hb := h1 (r + 1) hk
      simp only [Nat.max_def]
      split <;> omega
  exact haux (m - 1) (Nat.le_refl _)

/-! ### 4. Universal Integer Krawtchouk Reflection, Reciprocity, and Orthogonal Involution -/

/-- Exact integer Krawtchouk matrix entry
    `K_n(L, K) = ∑_{j=0}^L (-1)^j C(K, j) C(n - K, L - j)`. -/
def krawtchoukInt (n L K : Nat) : Int :=
  sumInt (L + 1) (fun j => signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int))

/-- **Universal Krawtchouk Reflection Symmetry (ALL `n, L, K ≤ n`)**:
    `K_n(L, n - K) = (-1)^L * K_n(L, K)`. -/
theorem krawtchoukInt_refl (n L K : Nat) (hK : K ≤ n) :
    krawtchoukInt n L (n - K) = signPow L * krawtchoukInt n L K := by
  unfold krawtchoukInt
  rw [← sumInt_mul_left, ← sumInt_rev (L + 1)]
  refine sumInt_congr (L + 1) _ _ (fun j hj => ?_)
  have hsub1 : L + 1 - 1 - j = L - j := by omega
  have hsub2 : L - (L - j) = j := by omega
  have hsub3 : n - (n - K) = K := by omega
  rw [hsub1, hsub2, hsub3, Nat.mul_comm (choose K j) (choose (n - K) (L - j))]
  have hs : signPow (L - j) = signPow L * signPow j := by
    have hL : (L - j) + j = L := by omega
    have h1 : signPow L = signPow (L - j) * signPow j := by
      rw [← signPow_add, hL]
    rw [h1, Int.mul_assoc, signPow_mul_self, Int.mul_one]
  rw [hs, Int.mul_assoc]

/-- Subset-triple binomial identity:
    `C(n, K) * C(K, j) = C(n, j) * C(n - j, K - j)` for `j ≤ K ≤ n`. -/
theorem choose_mul_choose_eq (n K j : Nat) (hj : j ≤ K) (hK : K ≤ n) :
    choose n K * choose K j = choose n j * choose (n - j) (K - j) := by
  induction n generalizing K j with
  | zero =>
    have hK0 : K = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hK0; subst hj0; rfl
  | succ r ih =>
    cases j with
    | zero =>
      simp [choose_zero_right]
    | succ j' =>
      cases K with
      | zero => omega
      | succ K' =>
        have hsub : r + 1 - (j' + 1) = r - j' := by omega
        have hsubK : K' + 1 - (j' + 1) = K' - j' := by omega
        rw [hsub, hsubK]
        -- Multiply both sides by `(j' + 1)` and apply `choose_mul_succ_right`!
        have h1 : choose (r + 1) (K' + 1) * (choose (K' + 1) (j' + 1) * (j' + 1)) =
            choose (r + 1) (K' + 1) * ((K' + 1) * choose K' j') := by
          rw [choose_mul_succ_right K' j']
        have h2 : choose (r + 1) (K' + 1) * (K' + 1) = (r + 1) * choose r K' :=
          choose_mul_succ_right r K'
        have h3 : choose (r + 1) (j' + 1) * (j' + 1) = (r + 1) * choose r j' :=
          choose_mul_succ_right r j'
        have hstep :
            (choose (r + 1) (K' + 1) * choose (K' + 1) (j' + 1)) * (j' + 1) =
              (choose (r + 1) (j' + 1) * choose (r - j') (K' - j')) * (j' + 1) := by
          calc
            (choose (r + 1) (K' + 1) * choose (K' + 1) (j' + 1)) * (j' + 1)
              = choose (r + 1) (K' + 1) * (choose (K' + 1) (j' + 1) * (j' + 1)) := by ac_rfl
            _ = choose (r + 1) (K' + 1) * ((K' + 1) * choose K' j') := h1
            _ = (choose (r + 1) (K' + 1) * (K' + 1)) * choose K' j' := by ac_rfl
            _ = ((r + 1) * choose r K') * choose K' j' := by rw [h2]
            _ = (r + 1) * (choose r K' * choose K' j') := by ac_rfl
            _ = (r + 1) * (choose r j' * choose (r - j') (K' - j')) := by
                rw [ih K' j' (by omega) (by omega)]
            _ = ((r + 1) * choose r j') * choose (r - j') (K' - j') := by ac_rfl
            _ = (choose (r + 1) (j' + 1) * (j' + 1)) * choose (r - j') (K' - j') := by rw [← h3]
            _ = (choose (r + 1) (j' + 1) * choose (r - j') (K' - j')) * (j' + 1) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < j' + 1) hstep

/-- Symmetric multinomial identity (for `j ≤ L ≤ n` and `j ≤ K ≤ n`):
    `C(n, K) * C(K, j) * C(n - K, L - j) = C(n, L) * C(L, j) * C(n - L, K - j)`. -/
theorem choose_krawtchouk_term_symm (n L K j : Nat)
    (hL : L ≤ n) (hK : K ≤ n) (hjL : j ≤ L) (hjK : j ≤ K) :
    choose n K * (choose K j * choose (n - K) (L - j)) =
      choose n L * (choose L j * choose (n - L) (K - j)) := by
  by_cases hsum : K + L - j ≤ n
  · have h1 := choose_mul_choose_eq n K j hjK hK
    have h2 := choose_mul_choose_eq n L j hjL hL
    have h3 := choose_mul_choose_eq (n - j) (n - K) (L - j) (by omega) (by omega)
    have hs1 : choose (n - j) (K - j) = choose (n - j) (n - K) := by
      have heq : (n - j) - (K - j) = n - K := by omega
      rw [← heq, choose_symm (n - j) (K - j) (by omega)]
    have hs3 : (n - j) - (L - j) = n - L := by omega
    calc
      choose n K * (choose K j * choose (n - K) (L - j))
        = (choose n K * choose K j) * choose (n - K) (L - j) := by ac_rfl
      _ = (choose n j * choose (n - j) (K - j)) * choose (n - K) (L - j) := by rw [h1]
      _ = choose n j * (choose (n - j) (n - K) * choose (n - K) (L - j)) := by
          rw [hs1]; ac_rfl
      _ = choose n j *
            (choose (n - j) (L - j) * choose ((n - j) - (L - j)) ((n - K) - (L - j))) := by
          rw [h3]
      _ = choose n j * (choose (n - j) (L - j) * choose (n - L) (K - j)) := by
          have hsym : choose (n - L) ((n - K) - (L - j)) = choose (n - L) (K - j) := by
            have heq : (n - L) - (K - j) = (n - K) - (L - j) := by omega
            rw [← heq, choose_symm (n - L) (K - j) (by omega)]
          rw [hs3, hsym]
      _ = (choose n j * choose (n - j) (L - j)) * choose (n - L) (K - j) := by ac_rfl
      _ = (choose n L * choose L j) * choose (n - L) (K - j) := by rw [← h2]
      _ = choose n L * (choose L j * choose (n - L) (K - j)) := by ac_rfl
  · rw [choose_eq_zero_of_lt (by omega : n - K < L - j),
      choose_eq_zero_of_lt (by omega : n - L < K - j)]
    simp

private theorem krawtchoukInt_trunc (n L K : Nat) :
    krawtchoukInt n L K =
      sumInt (Nat.min L K + 1)
        (fun j => signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int)) := by
  unfold krawtchoukInt
  by_cases hLK : L ≤ K
  · have hmin : Nat.min L K = L := by simp only [Nat.min_def]; split <;> omega
    rw [hmin]
  · have hmin : Nat.min L K = K := by simp only [Nat.min_def]; split <;> omega
    rw [hmin]
    have hdrop : ∀ d : Nat,
        sumInt (K + 1 + d)
          (fun j => signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int)) =
        sumInt (K + 1)
          (fun j => signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int)) := by
      intro d
      induction d with
      | zero => rfl
      | succ r ih =>
        rw [show K + 1 + (r + 1) = (K + 1 + r) + 1 by omega, sumInt, ih,
          choose_eq_zero_of_lt (by omega : K < K + 1 + r)]
        simp
    rw [show L + 1 = K + 1 + (L - K) by omega, hdrop (L - K)]

/-- **Universal Krawtchouk Reciprocity Theorem (ALL `n, L ≤ n, K ≤ n`)**:
    `C(n, K) * K_n(L, K) = C(n, L) * K_n(K, L)`. -/
theorem krawtchoukInt_reciprocity (n L K : Nat) (hL : L ≤ n) (hK : K ≤ n) :
    ((choose n K : Nat) : Int) * krawtchoukInt n L K =
      ((choose n L : Nat) : Int) * krawtchoukInt n K L := by
  rw [krawtchoukInt_trunc n L K, krawtchoukInt_trunc n K L,
    ← sumInt_mul_left, ← sumInt_mul_left]
  have hmin : Nat.min K L = Nat.min L K := by simp only [Nat.min_def]; split <;> split <;> omega
  rw [hmin]
  refine sumInt_congr (Nat.min L K + 1) _ _ (fun j hj => ?_)
  have hjL : j ≤ L := by simp only [Nat.min_def] at hj; split at hj <;> omega
  have hjK : j ≤ K := by simp only [Nat.min_def] at hj; split at hj <;> omega
  have hsym := choose_krawtchouk_term_symm n L K j hL hK hjL hjK
  have hcast :
      ((choose n K : Nat) : Int) * ((choose K j * choose (n - K) (L - j) : Nat) : Int) =
        ((choose n L : Nat) : Int) * ((choose L j * choose (n - L) (K - j) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hsym]
  calc
    ((choose n K : Nat) : Int) *
        (signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int))
      = signPow j *
          (((choose n K : Nat) : Int) * ((choose K j * choose (n - K) (L - j) : Nat) : Int)) := by
          ac_rfl
    _ = signPow j *
          (((choose n L : Nat) : Int) * ((choose L j * choose (n - L) (K - j) : Nat) : Int)) := by
          rw [hcast]
    _ = ((choose n L : Nat) : Int) *
          (signPow j * ((choose L j * choose (n - L) (K - j) : Nat) : Int)) := by
          ac_rfl

/-- Base evaluations of `krawtchoukInt` at `L = 0`. -/
theorem krawtchoukInt_zero_L (n K : Nat) : krawtchoukInt n 0 K = 1 := by
  simp [krawtchoukInt, sumInt, signPow, choose_zero_right]

/-- Krawtchouk step-up recurrence at `K ≤ n`:
    `K_{n+1}(L + 1, K) = K_n(L + 1, K) + K_n(L, K)`. -/
theorem krawtchoukInt_succ_left (n L K : Nat) (hK : K ≤ n) :
    krawtchoukInt (n + 1) (L + 1) K = krawtchoukInt n (L + 1) K + krawtchoukInt n L K := by
  unfold krawtchoukInt
  rw [sumInt_succ (L + 1), sumInt_succ (L + 1)]
  have hlast :
      signPow (L + 1) * ((choose K (L + 1) * choose (n + 1 - K) (L + 1 - (L + 1)) : Nat) : Int) =
      signPow (L + 1) * ((choose K (L + 1) * choose (n - K) (L + 1 - (L + 1)) : Nat) : Int) := by
    simp [choose_zero_right]
  rw [hlast]
  have hmid :
      sumInt (L + 1)
        (fun j => signPow j * ((choose K j * choose (n + 1 - K) (L + 1 - j) : Nat) : Int)) =
      sumInt (L + 1)
        (fun j => signPow j * ((choose K j * choose (n - K) (L + 1 - j) : Nat) : Int)) +
      sumInt (L + 1)
        (fun j => signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int)) := by
    rw [← sumInt_add]
    refine sumInt_congr (L + 1) _ _ (fun j hj => ?_)
    have h1 : n + 1 - K = (n - K) + 1 := by omega
    have h2 : L + 1 - j = (L - j) + 1 := by omega
    rw [h1, h2, choose_succ_succ, Nat.mul_add, Int.natCast_add, Int.mul_add]
    omega
  rw [hmid]
  omega

/-- Krawtchouk step-up recurrence at `K + 1 ≤ n + 1`:
    `K_{n+1}(L + 1, K + 1) = K_n(L + 1, K) - K_n(L, K)`. -/
theorem krawtchoukInt_succ_right (n L K : Nat) (hK : K ≤ n) :
    krawtchoukInt (n + 1) (L + 1) (K + 1) = krawtchoukInt n (L + 1) K - krawtchoukInt n L K := by
  unfold krawtchoukInt
  have hsub : n + 1 - (K + 1) = n - K := by omega
  rw [hsub, sumInt_succ_shift (L + 1), sumInt_succ_shift (L + 1)]
  have hs0 : signPow 0 = 1 := rfl
  simp only [hs0, choose_zero_right, Nat.one_mul, Nat.sub_zero, Int.one_mul]
  have hsplit :
      sumInt (L + 1)
        (fun j =>
          signPow (j + 1) *
            ((choose (K + 1) (j + 1) * choose (n - K) (L + 1 - (j + 1)) : Nat) : Int)) =
      sumInt (L + 1)
        (fun j =>
          signPow (j + 1) * ((choose K (j + 1) * choose (n - K) (L + 1 - (j + 1)) : Nat) : Int)) -
      sumInt (L + 1)
        (fun j => signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int)) := by
    have hadd :
        sumInt (L + 1)
          (fun j =>
            signPow (j + 1) *
              ((choose (K + 1) (j + 1) * choose (n - K) (L + 1 - (j + 1)) : Nat) : Int)) =
        sumInt (L + 1)
          (fun j =>
            signPow (j + 1) *
              ((choose K (j + 1) * choose (n - K) (L + 1 - (j + 1)) : Nat) : Int)) +
        sumInt (L + 1)
          (fun j => - (signPow j * ((choose K j * choose (n - K) (L - j) : Nat) : Int))) := by
      rw [← sumInt_add]
      refine sumInt_congr (L + 1) _ _ (fun j _ => ?_)
      have hlj : L + 1 - (j + 1) = L - j := by omega
      rw [choose_succ_succ, Nat.add_mul, Int.natCast_add, Int.mul_add, hlj, signPow_succ,
        Int.neg_mul]
      omega
    rw [hadd, sumInt_neg]
    omega
  rw [hsplit]
  omega

/-- Weighted Krawtchouk inner product `∑_{K=0}^n C(n, K) * K_n(L, K) * K_n(J, K)`. -/
def krawtchoukWeightedSum (n L J : Nat) : Int :=
  sumInt (n + 1)
    (fun K => ((choose n K : Nat) : Int) * krawtchoukInt n L K * krawtchoukInt n J K)

private theorem krawtchoukInt_gt_zero (n L K : Nat) (hL : n < L) (hK : K ≤ n) :
    krawtchoukInt n L K = 0 := by
  unfold krawtchoukInt
  rw [sumInt_congr (L + 1) _ (fun _ => 0) (fun j hj => ?_), sumInt_zero]
  by_cases hjK : K < j
  · rw [choose_eq_zero_of_lt hjK]; simp
  · rw [choose_eq_zero_of_lt (by omega : n - K < L - j)]; simp

private theorem krawtchoukWeightedSum_split (n L J : Nat) :
    krawtchoukWeightedSum (n + 1) L J =
      sumInt (n + 1)
        (fun K =>
          ((choose n K : Nat) : Int) *
            (krawtchoukInt (n + 1) L K * krawtchoukInt (n + 1) J K +
              krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1))) := by
  unfold krawtchoukWeightedSum
  rw [sumInt_succ_shift (n + 1)]
  simp only [choose_zero_right]
  have htail :
      sumInt (n + 1)
        (fun K =>
          ((choose (n + 1) (K + 1) : Nat) : Int) *
            krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) =
      sumInt (n + 1)
        (fun K =>
          ((choose n K : Nat) : Int) *
            krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) +
      sumInt (n + 1)
        (fun K =>
          ((choose n (K + 1) : Nat) : Int) *
            krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) := by
    rw [← sumInt_add]
    refine sumInt_congr (n + 1) _ _ (fun K _ => ?_)
    rw [choose_succ_succ, Int.natCast_add, Int.add_mul, Int.add_mul]
  rw [htail]
  have hshift :
      ((1 : Nat) : Int) * krawtchoukInt (n + 1) L 0 * krawtchoukInt (n + 1) J 0 +
      sumInt (n + 1)
        (fun K =>
          ((choose n (K + 1) : Nat) : Int) *
            krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) =
      sumInt (n + 1)
        (fun K =>
          ((choose n K : Nat) : Int) *
            krawtchoukInt (n + 1) L K * krawtchoukInt (n + 1) J K) := by
    have hlast :
        sumInt (n + 1)
          (fun K =>
            ((choose n (K + 1) : Nat) : Int) *
              krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) =
        sumInt n
          (fun K =>
            ((choose n (K + 1) : Nat) : Int) *
              krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) := by
      rw [sumInt, choose_eq_zero_of_lt (by omega : n < n + 1)]
      simp
    rw [hlast, sumInt_succ_shift n]
    simp only [choose_zero_right]
  have hcomb :
      sumInt (n + 1)
        (fun K =>
          ((choose n K : Nat) : Int) *
            krawtchoukInt (n + 1) L K * krawtchoukInt (n + 1) J K) +
      sumInt (n + 1)
        (fun K =>
          ((choose n K : Nat) : Int) *
            krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1)) =
      sumInt (n + 1)
        (fun K =>
          ((choose n K : Nat) : Int) *
            (krawtchoukInt (n + 1) L K * krawtchoukInt (n + 1) J K +
              krawtchoukInt (n + 1) L (K + 1) * krawtchoukInt (n + 1) J (K + 1))) := by
    rw [← sumInt_add]
    refine sumInt_congr (n + 1) _ _ (fun K _ => ?_)
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  omega

/-- **Universal Weighted Krawtchouk Orthogonality Theorem (ALL `n, L, J`)**:
    `∑_{K=0}^n C(n, K) * K_n(L, K) * K_n(J, K) = if L = J then 2^n * C(n, L) else 0`. -/
theorem krawtchoukWeightedSum_eq (n L J : Nat) :
    krawtchoukWeightedSum n L J =
      if L = J then ((2 ^ n * choose n L : Nat) : Int) else 0 := by
  induction n generalizing L J with
  | zero =>
    cases L with
    | zero =>
      cases J with
      | zero => decide
      | succ J' =>
        unfold krawtchoukWeightedSum
        simp [sumInt, krawtchoukInt_gt_zero 0 (J' + 1) 0 (by omega) (Nat.le_refl 0)]
    | succ L' =>
      unfold krawtchoukWeightedSum
      rw [sumInt, sumInt, krawtchoukInt_gt_zero 0 (L' + 1) 0 (by omega) (Nat.le_refl 0)]
      split
      · rw [choose_eq_zero_of_lt (by omega : 0 < L' + 1)]; simp
      · simp
  | succ r ih =>
    rw [krawtchoukWeightedSum_split]
    cases L with
    | zero =>
      cases J with
      | zero =>
        have hcongr :
            sumInt (r + 1)
              (fun K =>
                ((choose r K : Nat) : Int) *
                  (krawtchoukInt (r + 1) 0 K * krawtchoukInt (r + 1) 0 K +
                    krawtchoukInt (r + 1) 0 (K + 1) * krawtchoukInt (r + 1) 0 (K + 1))) =
            2 * sumInt (r + 1) (fun K => ((choose r K : Nat) : Int)) := by
          rw [← sumInt_mul_left]
          refine sumInt_congr (r + 1) _ _ (fun K _ => ?_)
          rw [krawtchoukInt_zero_L, krawtchoukInt_zero_L]
          omega
        rw [hcongr, sumInt_ofNat, sumNat_choose_eq_two_pow, choose_zero_right, Nat.mul_one,
          Nat.pow_succ, Int.natCast_mul]
        simp only [↓reduceIte]
        change 2 * ((2 ^ r : Nat) : Int) = ((2 ^ r : Nat) : Int) * 2
        exact Int.mul_comm _ _
      | succ J' =>
        have hcongr :
            sumInt (r + 1)
              (fun K =>
                ((choose r K : Nat) : Int) *
                  (krawtchoukInt (r + 1) 0 K * krawtchoukInt (r + 1) (J' + 1) K +
                    krawtchoukInt (r + 1) 0 (K + 1) * krawtchoukInt (r + 1) (J' + 1) (K + 1))) =
            2 * krawtchoukWeightedSum r 0 (J' + 1) := by
          unfold krawtchoukWeightedSum
          rw [← sumInt_mul_left]
          refine sumInt_congr (r + 1) _ _ (fun K hK => ?_)
          rw [krawtchoukInt_zero_L, krawtchoukInt_zero_L, krawtchoukInt_zero_L,
            krawtchoukInt_succ_left r J' K (by omega),
            krawtchoukInt_succ_right r J' K (by omega)]
          have hlin : ∀ c a b : Int, c * (1 * (a + b) + 1 * (a - b)) = 2 * (c * 1 * a) := by
            intro c a b
            have h1 : 1 * (a + b) + 1 * (a - b) = 2 * a := by omega
            rw [h1, Int.mul_one]
            ac_rfl
          exact hlin _ _ _
        rw [hcongr, ih 0 (J' + 1)]
        simp
    | succ L' =>
      cases J with
      | zero =>
        have hcongr :
            sumInt (r + 1)
              (fun K =>
                ((choose r K : Nat) : Int) *
                  (krawtchoukInt (r + 1) (L' + 1) K * krawtchoukInt (r + 1) 0 K +
                    krawtchoukInt (r + 1) (L' + 1) (K + 1) * krawtchoukInt (r + 1) 0 (K + 1))) =
            2 * krawtchoukWeightedSum r (L' + 1) 0 := by
          unfold krawtchoukWeightedSum
          rw [← sumInt_mul_left]
          refine sumInt_congr (r + 1) _ _ (fun K hK => ?_)
          rw [krawtchoukInt_zero_L, krawtchoukInt_zero_L, krawtchoukInt_zero_L,
            krawtchoukInt_succ_left r L' K (by omega),
            krawtchoukInt_succ_right r L' K (by omega)]
          have hlin : ∀ c a b : Int, c * ((a + b) * 1 + (a - b) * 1) = 2 * (c * a * 1) := by
            intro c a b
            have h1 : (a + b) * 1 + (a - b) * 1 = 2 * a := by omega
            rw [h1, Int.mul_one]
            ac_rfl
          exact hlin _ _ _
        rw [hcongr, ih (L' + 1) 0]
        simp
      | succ J' =>
        have hcongr :
            sumInt (r + 1)
              (fun K =>
                ((choose r K : Nat) : Int) *
                  (krawtchoukInt (r + 1) (L' + 1) K * krawtchoukInt (r + 1) (J' + 1) K +
                    krawtchoukInt (r + 1) (L' + 1) (K + 1) *
                      krawtchoukInt (r + 1) (J' + 1) (K + 1))) =
            2 * krawtchoukWeightedSum r (L' + 1) (J' + 1) + 2 * krawtchoukWeightedSum r L' J' := by
          unfold krawtchoukWeightedSum
          rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_add]
          refine sumInt_congr (r + 1) _ _ (fun K hK => ?_)
          rw [krawtchoukInt_succ_left r L' K (by omega),
            krawtchoukInt_succ_right r L' K (by omega),
            krawtchoukInt_succ_left r J' K (by omega),
            krawtchoukInt_succ_right r J' K (by omega)]
          have hlin : ∀ c a b x y : Int,
              c * ((a + b) * (x + y) + (a - b) * (x - y)) =
                2 * (c * a * x) + 2 * (c * b * y) := by
            intro c a b x y
            have h1 : (a + b) * (x + y) + (a - b) * (x - y) = 2 * (a * x) + 2 * (b * y) := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
              omega
            rw [h1, Int.mul_add]
            have ha : c * (2 * (a * x)) = 2 * (c * a * x) := by ac_rfl
            have hb : c * (2 * (b * y)) = 2 * (c * b * y) := by ac_rfl
            rw [ha, hb]
          exact hlin _ _ _ _ _
        rw [hcongr, ih (L' + 1) (J' + 1), ih L' J']
        by_cases hLJ : L' = J'
        · subst hLJ
          simp only [↓reduceIte]
          rw [choose_succ_succ, Nat.pow_succ, Nat.mul_add, Int.natCast_add,
            Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
          have h1 : ((2 ^ r : Nat) : Int) * 2 * ((choose r L' : Nat) : Int) =
              2 * (((2 ^ r : Nat) : Int) * ((choose r L' : Nat) : Int)) := by ac_rfl
          have h2 : ((2 ^ r : Nat) : Int) * 2 * ((choose r (L' + 1) : Nat) : Int) =
              2 * (((2 ^ r : Nat) : Int) * ((choose r (L' + 1) : Nat) : Int)) := by ac_rfl
          change 2 * (((2 ^ r : Nat) : Int) * ((choose r (L' + 1) : Nat) : Int)) +
              2 * (((2 ^ r : Nat) : Int) * ((choose r L' : Nat) : Int)) =
            ((2 ^ r : Nat) : Int) * 2 * ((choose r L' : Nat) : Int) +
              ((2 ^ r : Nat) : Int) * 2 * ((choose r (L' + 1) : Nat) : Int)
          rw [h1, h2]
          omega
        · simp [hLJ]

/-- **Universal Integer Krawtchouk Involution Theorem (ALL `n`, ALL `L`, ALL `J ≤ n`)**:
    `∑_{K=0}^n K_n(L, K) * K_n(K, J) = if L = J then 2^n else 0`. -/
theorem krawtchoukInt_involution (n L J : Nat) (hJ : J ≤ n) :
    sumInt (n + 1) (fun K => krawtchoukInt n L K * krawtchoukInt n K J) =
      if L = J then ((2 ^ n : Nat) : Int) else 0 := by
  have hcpos : 0 < choose n J := choose_pos_of_le n J hJ
  have hcne : ((choose n J : Nat) : Int) ≠ 0 := by omega
  have hmul :
      ((choose n J : Nat) : Int) *
        sumInt (n + 1) (fun K => krawtchoukInt n L K * krawtchoukInt n K J) =
      ((choose n J : Nat) : Int) * (if L = J then ((2 ^ n : Nat) : Int) else 0) := by
    rw [← sumInt_mul_left]
    have hcongr :
        sumInt (n + 1)
          (fun K => ((choose n J : Nat) : Int) * (krawtchoukInt n L K * krawtchoukInt n K J)) =
        krawtchoukWeightedSum n L J := by
      unfold krawtchoukWeightedSum
      refine sumInt_congr (n + 1) _ _ (fun K hK => ?_)
      have hrec := krawtchoukInt_reciprocity n J K hJ (by omega)
      calc
        ((choose n J : Nat) : Int) * (krawtchoukInt n L K * krawtchoukInt n K J)
          = krawtchoukInt n L K * (((choose n J : Nat) : Int) * krawtchoukInt n K J) := by ac_rfl
        _ = krawtchoukInt n L K * (((choose n K : Nat) : Int) * krawtchoukInt n J K) := by
            rw [hrec]
        _ = ((choose n K : Nat) : Int) * krawtchoukInt n L K * krawtchoukInt n J K := by ac_rfl
    rw [hcongr, krawtchoukWeightedSum_eq n L J]
    by_cases hEq : L = J
    · subst hEq
      simp only [↓reduceIte, Int.natCast_mul]
      exact Int.mul_comm _ _
    · simp [hEq]
  exact Int.eq_of_mul_eq_mul_left hcne hmul

end Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions
