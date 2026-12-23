/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions

/-!
# Papers.real_clifford_fierz_crossing.CliffordZqWeylHeisenberg

Module 5: Universal `Z_q` Weyl-Heisenberg Row-Cut Non-Commuting Pair Counting (`∀ q ≥ 2`).

Establishes four universal modular counting and obstruction theorems over Lean `Init`:
  1. **Universal `Z_q` Abelianization Obstruction**:
     `zqNoncommPairs q = 0 ↔ q = 2` for every modulus `q ≥ 2`.
  2. **Universal Even-Modulus `16`-Lift Identity**:
     `zqNoncommPairs (2 * m) = 16 * zmNonzeroDetPairs m` for all `m : Nat`.
  3. **Universal Odd-Prime `GL_2(F_p)` Counting Theorem**:
     `zqNoncommPairs p = p * (p - 1) * (p * p - 1)` for every odd prime `p`.
  4. **Universal Composite Prime-Square Obstruction**:
     `zqNoncommPairs (p * p) < (p * p) * (p * p - 1) * (p * p * (p * p) - 1)` for every
     odd prime `p`, proving that the naive prime formula fails at every composite odd square `p^2`.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordZqWeylHeisenberg

open Papers.real_clifford_fierz_crossing.CliffordGenerators
open Papers.real_clifford_fierz_crossing.CliffordFierzIdentity
open Papers.real_clifford_fierz_crossing.CliffordEntropyRate
open Papers.real_clifford_fierz_crossing.CliffordDiscoveryExtensions

/-! ### 5. Universal `Z_q` Weyl-Heisenberg Row-Cut Non-Commuting Pair Counting (`∀ q ≥ 2`) -/

/-- Exact modular determinant non-vanishing indicator: `1` iff `a'*b - a*b' ≢ 0 (mod m)`. -/
def zmNonzeroDetInd (m a b ap bp : Nat) : Nat :=
  if (((ap : Int) * (b : Int) - (a : Int) * (bp : Int)) % (m : Int)) == 0 then 0 else 1

/-- Exact `Z_q` Weyl-Heisenberg row-cut commutator non-vanishing indicator:
    `1` iff `2 * (a'*b - a*b') ≢ 0 (mod q)`. -/
def zqNoncommInd (q a b ap bp : Nat) : Nat :=
  if ((2 * ((ap : Int) * (b : Int) - (a : Int) * (bp : Int))) % (q : Int)) == 0 then 0 else 1

/-- Exact number of pairs `((a, b), (a', b')) ∈ (Z/mZ)^4` with nonzero determinant mod `m`. -/
def zmNonzeroDetPairs (m : Nat) : Nat :=
  sumNat m (fun a => sumNat m (fun b => sumNat m (fun ap => sumNat m (fun bp =>
    zmNonzeroDetInd m a b ap bp))))

/-- Exact number of non-commuting pairs `((a, b), (a', b')) ∈ (Z/qZ)^4` under the
    `Z_q`-Clifford row-cut Weyl-Heisenberg commutator `2*(a'*b - a*b') ≢ 0 (mod q)`. -/
def zqNoncommPairs (q : Nat) : Nat :=
  sumNat q (fun a => sumNat q (fun b => sumNat q (fun ap => sumNat q (fun bp =>
    zqNoncommInd q a b ap bp))))

/-- Primality predicate on `Nat` (self-contained over Lean `Init`). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem nat_bezout (a b : Nat) :
    ∃ s t : Int, (a : Int) * s + (b : Int) * t = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      simp [Nat.gcd_zero_right]
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      obtain ⟨s', t', hst⟩ := ih (a % b) hlt b
      refine ⟨t', s' - ((a / b : Nat) : Int) * t', ?_⟩
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        have hi : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := by rw [h]
        rw [Int.natCast_add, Int.natCast_mul] at hi
        omega
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      rw [hgcd, ← hst, hdiv, Int.mul_sub, Int.sub_mul]
      have h1 : (b : Int) * (((a / b : Nat) : Int) * t') =
          ((b : Int) * ((a / b : Nat) : Int)) * t' := by ac_rfl
      rw [h1]
      omega

private theorem coprime_bezout (a b : Nat) (h : Nat.gcd a b = 1) :
    ∃ s t : Int, (a : Int) * s + (b : Int) * t = 1 := by
  obtain ⟨s, t, hst⟩ := nat_bezout a b
  rw [h] at hst
  exact ⟨s, t, hst⟩

private theorem ite_beq_zero_eq (x y : Int) (hiff : x = 0 ↔ y = 0) :
    (if (x == 0) then (0 : Nat) else 1) = (if (y == 0) then 0 else 1) := by
  by_cases hx : x = 0
  · have hy := hiff.mp hx
    simp [hx, hy]
  · have hy : y ≠ 0 := fun hc => hx (hiff.mpr hc)
    simp [hx, hy]

private theorem ite_beq_zero_comp_add (x y : Int) (hiff : x = 0 ↔ y = 0) :
    (if (x == 0) then (0 : Nat) else 1) + (if (y == 0) then 1 else 0) = 1 := by
  by_cases hx : x = 0
  · have hy := hiff.mp hx
    simp [hx, hy]
  · have hy : y ≠ 0 := fun hc => hx (hiff.mpr hc)
    simp [hx, hy]

private theorem sumNat_eq_zero_iff (n : Nat) (f : Nat → Nat) :
    sumNat n f = 0 ↔ ∀ k, k < n → f k = 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkm : k = m
      · subst hkm; exact h2
      · exact h1 k (by omega)
    · intro h
      exact ⟨fun k hk => h k (by omega), h m (Nat.lt_succ_self m)⟩

/-- **Universal `Z_q` Abelianization Obstruction (ALL `q ≥ 2`)**:
    Among all moduli `q ≥ 2`, the `Z_q` row-cut Weyl-Heisenberg commutator vanishes on all
    pairs (`zqNoncommPairs q = 0`) if and only if `q = 2`. -/
theorem zqNoncommPairs_eq_zero_iff (q : Nat) (hq : 2 ≤ q) :
    zqNoncommPairs q = 0 ↔ q = 2 := by
  constructor
  · intro h0
    by_cases h2 : q = 2
    · exact h2
    · have hgt : 2 < q := by omega
      unfold zqNoncommPairs at h0
      have ha := (sumNat_eq_zero_iff q _).mp h0 0 (by omega)
      have hb := (sumNat_eq_zero_iff q _).mp ha 1 (by omega)
      have hap := (sumNat_eq_zero_iff q _).mp hb 1 (by omega)
      have hbp := (sumNat_eq_zero_iff q _).mp hap 0 (by omega)
      unfold zqNoncommInd at hbp
      have hrem : (2 : Int) % (q : Int) = (2 : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simp at hbp
      omega
  · intro h2
    subst h2
    decide

private theorem sumNat_add_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun k => f (a + k)) := by
  induction b with
  | zero => simp [sumNat]
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by omega, sumNat, sumNat, ih]
    omega

private theorem sumNat_two_mul_periodic (m : Nat) (f : Nat → Nat)
    (hper : ∀ k, k < m → f (m + k) = f k) :
    sumNat (2 * m) f = 2 * sumNat m f := by
  rw [show 2 * m = m + m by omega, sumNat_add_split m m f]
  rw [sumNat_congr m (fun k => f (m + k)) f hper]
  omega

private theorem zqNoncommInd_even_mod (m a b ap bp : Nat) :
    zqNoncommInd (2 * m) a b ap bp = zmNonzeroDetInd m (a % m) (b % m) (ap % m) (bp % m) := by
  unfold zqNoncommInd zmNonzeroDetInd
  have hiff :
      (2 * ((ap : Int) * (b : Int) - (a : Int) * (bp : Int))) % ((2 * m : Nat) : Int) = 0 ↔
      (((ap % m : Nat) : Int) * ((b % m : Nat) : Int) -
        ((a % m : Nat) : Int) * ((bp % m : Nat) : Int)) % (m : Int) = 0 := by
    have h2dvd : ∀ x : Int,
        (2 * x) % ((2 * m : Nat) : Int) = 0 ↔ x % (m : Int) = 0 := by
      intro x
      have h2m : ((2 * m : Nat) : Int) = 2 * (m : Int) := by rw [Int.natCast_mul]; rfl
      rw [h2m]
      constructor
      · intro h
        rcases Int.dvd_of_emod_eq_zero h with ⟨k, hk⟩
        have h1 : 2 * x = 2 * ((m : Int) * k) := by rw [hk, Int.mul_assoc]
        have hx : x = (m : Int) * k := by omega
        exact Int.emod_eq_zero_of_dvd ⟨k, hx⟩
      · intro h
        rcases Int.dvd_of_emod_eq_zero h with ⟨k, hk⟩
        exact Int.emod_eq_zero_of_dvd ⟨k, by rw [hk]; ac_rfl⟩
    rw [h2dvd]
    have hcong :
        ((ap : Int) * (b : Int) - (a : Int) * (bp : Int)) % (m : Int) =
        (((ap % m : Nat) : Int) * ((b % m : Nat) : Int) -
          ((a % m : Nat) : Int) * ((bp % m : Nat) : Int)) % (m : Int) := by
      have hm_nat : ∀ x : Nat, ((x % m : Nat) : Int) = (x : Int) % (m : Int) := fun x =>
        Int.natCast_emod x m
      rw [hm_nat ap, hm_nat b, hm_nat a, hm_nat bp]
      have hR :
          (((ap : Int) % (m : Int)) * ((b : Int) % (m : Int)) -
            ((a : Int) % (m : Int)) * ((bp : Int) % (m : Int))) % (m : Int) =
          ((((ap : Int) % (m : Int)) * ((b : Int) % (m : Int))) % (m : Int) -
            (((a : Int) % (m : Int)) * ((bp : Int) % (m : Int))) % (m : Int)) % (m : Int) :=
        Int.sub_emod _ _ _
      rw [hR, Int.sub_emod, Int.mul_emod (ap : Int), Int.mul_emod (a : Int),
        Int.mul_emod ((ap : Int) % (m : Int)), Int.mul_emod ((a : Int) % (m : Int)),
        Int.emod_emod, Int.emod_emod, Int.emod_emod, Int.emod_emod]
    rw [hcong]
  exact ite_beq_zero_eq _ _ hiff

/-- **Universal Even-Modulus `16`-Lift Identity (ALL `m ≥ 1`)**:
    `zqNoncommPairs (2 * m) = 16 * zmNonzeroDetPairs m`. -/
theorem zqNoncommPairs_even_lift (m : Nat) :
    zqNoncommPairs (2 * m) = 16 * zmNonzeroDetPairs m := by
  unfold zqNoncommPairs zmNonzeroDetPairs
  have h1 : ∀ a b ap,
      sumNat (2 * m) (fun bp => zqNoncommInd (2 * m) a b ap bp) =
      2 * sumNat m (fun bp => zmNonzeroDetInd m (a % m) (b % m) (ap % m) bp) := by
    intro a b ap
    rw [sumNat_two_mul_periodic m _ (fun bp _ => by
      rw [zqNoncommInd_even_mod, zqNoncommInd_even_mod, Nat.add_mod_left])]
    congr 1
    refine sumNat_congr m _ _ (fun bp hbp => ?_)
    rw [zqNoncommInd_even_mod, Nat.mod_eq_of_lt hbp]
  have h2 : ∀ a b,
      sumNat (2 * m) (fun ap => sumNat (2 * m) (fun bp => zqNoncommInd (2 * m) a b ap bp)) =
      4 * sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) (b % m) ap bp)) := by
    intro a b
    rw [sumNat_congr (2 * m) _ _ (fun ap _ => h1 a b ap), sumNat_mul_left]
    rw [sumNat_two_mul_periodic m _ (fun ap _ => by simp [Nat.add_mod_left])]
    have hcongr :
        sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) (b % m) (ap % m) bp)) =
        sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) (b % m) ap bp)) := by
      refine sumNat_congr m _ _ (fun ap hap => by rw [Nat.mod_eq_of_lt hap])
    rw [hcongr]
    omega
  have h3 : ∀ a,
      sumNat (2 * m) (fun b =>
        sumNat (2 * m) (fun ap => sumNat (2 * m) (fun bp => zqNoncommInd (2 * m) a b ap bp))) =
      8 * sumNat m (fun b =>
        sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) b ap bp))) := by
    intro a
    rw [sumNat_congr (2 * m) _ _ (fun b _ => h2 a b), sumNat_mul_left]
    rw [sumNat_two_mul_periodic m _ (fun b _ => by simp [Nat.add_mod_left])]
    have hcongr :
        sumNat m (fun b =>
          sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) (b % m) ap bp))) =
        sumNat m (fun b =>
          sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) b ap bp))) := by
      refine sumNat_congr m _ _ (fun b hb => by rw [Nat.mod_eq_of_lt hb])
    rw [hcongr]
    omega
  rw [sumNat_congr (2 * m) _ _ (fun a _ => h3 a), sumNat_mul_left]
  rw [sumNat_two_mul_periodic m _ (fun a _ => by simp [Nat.add_mod_left])]
  have hcongr :
      sumNat m (fun a =>
        sumNat m (fun b =>
          sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m (a % m) b ap bp)))) =
      sumNat m (fun a =>
        sumNat m (fun b =>
          sumNat m (fun ap => sumNat m (fun bp => zmNonzeroDetInd m a b ap bp)))) := by
    refine sumNat_congr m _ _ (fun a ha => by rw [Nat.mod_eq_of_lt ha])
  rw [hcongr]
  omega

/-- Exact count of solutions `x < p` to `a * x ≡ c (mod p)` for prime `p` and `0 < a < p`. -/
private theorem linear_cong_unique_prime (p a c : Nat) (hp : IsPrimeNat p)
    (ha0 : 0 < a) (hap : a < p) :
    sumNat p (fun x => if (((a : Int) * (x : Int) - (c : Int)) % (p : Int)) == 0 then 1 else 0) =
      1 := by
  -- Use Bezout's identity from `Nat.gcd a p = 1` (since `p` is prime and `0 < a < p`).
  have hgcd : Nat.gcd a p = 1 := by
    have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    rcases hp.2 (Nat.gcd a p) hdvd with h1 | hp_eq
    · exact h1
    · have hle : Nat.gcd a p ≤ a := Nat.gcd_le_left p ha0
      omega
  obtain ⟨s, t, hbez⟩ := coprime_bezout a p hgcd
  let x0Int : Int := ((c : Int) * s) % (p : Int)
  have hx0_nn : 0 ≤ x0Int := Int.emod_nonneg _ (by have := hp.1; omega)
  have hx0_lt : x0Int < (p : Int) := Int.emod_lt_of_pos _ (by have := hp.1; omega)
  let x0 : Nat := x0Int.toNat
  have hx0_cast : (x0 : Int) = x0Int := Int.toNat_of_nonneg hx0_nn
  have hx0_nat_lt : x0 < p := by omega
  have hsol : ((a : Int) * (x0 : Int) - (c : Int)) % (p : Int) = 0 := by
    have hmul : ((a : Int) * s) % (p : Int) = 1 % (p : Int) := by
      have heq : (a : Int) * s = 1 - (p : Int) * t := by omega
      rw [heq, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    have h1 : ((a : Int) * (x0 : Int)) % (p : Int) = ((c : Int) * ((a : Int) * s)) % (p : Int) := by
      rw [hx0_cast]
      dsimp only [x0Int]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      congr 1; ac_rfl
    rw [Int.sub_emod, h1, Int.mul_emod (c : Int), hmul, ← Int.mul_emod, Int.mul_one,
      Int.sub_self, Int.zero_emod]
  have huniq : ∀ x : Nat, x < p →
      ((a : Int) * (x : Int) - (c : Int)) % (p : Int) = 0 → x = x0 := by
    intro x hxp hx
    have hdiff : ((a : Int) * ((x : Int) - (x0 : Int))) % (p : Int) = 0 := by
      have heq : (a : Int) * ((x : Int) - (x0 : Int)) =
          ((a : Int) * (x : Int) - (c : Int)) - ((a : Int) * (x0 : Int) - (c : Int)) := by
        rw [Int.mul_sub]; omega
      rw [heq, Int.sub_emod, hx, hsol, Int.sub_self, Int.zero_emod]
    have hdvd_p : (p : Int) ∣ (a : Int) * ((x : Int) - (x0 : Int)) :=
      Int.dvd_of_emod_eq_zero hdiff
    have hmul_s : (p : Int) ∣ ((a : Int) * s) * ((x : Int) - (x0 : Int)) := by
      rcases hdvd_p with ⟨k, hk⟩
      refine ⟨k * s, ?_⟩
      calc
        (a : Int) * s * ((x : Int) - (x0 : Int))
          = (a : Int) * ((x : Int) - (x0 : Int)) * s := by ac_rfl
        _ = ((p : Int) * k) * s := by rw [hk]
        _ = (p : Int) * (k * s) := by ac_rfl
    have hdvd_diff : (p : Int) ∣ (x : Int) - (x0 : Int) := by
      have heq : (x : Int) - (x0 : Int) =
          ((a : Int) * s) * ((x : Int) - (x0 : Int)) +
            (p : Int) * (t * ((x : Int) - (x0 : Int))) := by
        calc
          (x : Int) - (x0 : Int)
            = 1 * ((x : Int) - (x0 : Int)) := (Int.one_mul _).symm
          _ = ((a : Int) * s + (p : Int) * t) * ((x : Int) - (x0 : Int)) := by rw [hbez]
          _ = (a : Int) * s * ((x : Int) - (x0 : Int)) +
                (p : Int) * (t * ((x : Int) - (x0 : Int))) := by
                rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
      rw [heq]
      exact Int.dvd_add hmul_s (Int.dvd_mul_right _ _)
    rcases hdvd_diff with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_cases hqp : q ≥ 1
      · have : (p : Int) * q ≥ (p : Int) := by
          have := Int.mul_le_mul_of_nonneg_left hqp (by have := hp.1; omega : (0 : Int) ≤ p)
          omega
        omega
      · by_cases hqn : q ≤ -1
        · have : (p : Int) * q ≤ -(p : Int) := by
            have := Int.mul_le_mul_of_nonneg_left hqn (by have := hp.1; omega : (0 : Int) ≤ p)
            omega
          omega
        · omega
    subst hq0
    omega
  have hcongr :
      sumNat p (fun x => if (((a : Int) * (x : Int) - (c : Int)) % (p : Int)) == 0 then 1 else 0) =
      sumNat p (fun x => if x = x0 then 1 else 0) := by
    refine sumNat_congr p _ _ (fun x hxp => ?_)
    by_cases hxeq : x = x0
    · subst hxeq; simp [hsol]
    · have hne : ((a : Int) * (x : Int) - (c : Int)) % (p : Int) ≠ 0 :=
        fun hc => hxeq (huniq x hxp hc)
      simp [hxeq, hne]
  rw [hcongr]
  have hdelta := sumInt_delta p x0 hx0_nat_lt 1
  have hcast :
      sumInt p (fun x => if x = x0 then (1 : Int) else 0) =
        ((sumNat p (fun x => if x = x0 then 1 else 0) : Nat) : Int) := by
    rw [← sumInt_ofNat]
    refine sumInt_congr p _ _ (fun x _ => by split <;> rfl)
  rw [hcast] at hdelta
  exact Int.ofNat.inj hdelta

private theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih, Nat.succ_mul]

/-- **Universal Odd-Prime `GL_2(F_p)` Non-Commuting Pair Counting Theorem**:
    For EVERY odd prime `p`, the exact count of non-commuting pairs in `(Z/pZ)^4`
    equals `|GL_2(F_p)| = p * (p - 1) * (p * p - 1)`. -/
theorem zqNoncommPairs_odd_prime_eq (p : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    zqNoncommPairs p = p * (p - 1) * (p * p - 1) := by
  -- Step 1: For odd prime `p`, `2 * det ≡ 0 (mod p) ↔ det ≡ 0 (mod p)`.
  have h2eq : zqNoncommPairs p = zmNonzeroDetPairs p := by
    unfold zqNoncommPairs zmNonzeroDetPairs
    refine sumNat_congr p _ _ (fun a _ => sumNat_congr p _ _ (fun b _ =>
      sumNat_congr p _ _ (fun ap _ => sumNat_congr p _ _ (fun bp _ => ?_))))
    unfold zqNoncommInd zmNonzeroDetInd
    let d : Int := (ap : Int) * (b : Int) - (a : Int) * (bp : Int)
    have hiff : (2 * d) % (p : Int) = 0 ↔ d % (p : Int) = 0 := by
      constructor
      · intro h2d
        have hgcd2 : Nat.gcd 2 p = 1 := by
          have hdvd : Nat.gcd 2 p ∣ p := Nat.gcd_dvd_right 2 p
          rcases hp.2 (Nat.gcd 2 p) hdvd with h1 | hpeq
          · exact h1
          · have hle : Nat.gcd 2 p ≤ 2 := Nat.gcd_le_left p (by omega)
            have := hp.1
            omega
        obtain ⟨s, t, hbez⟩ := coprime_bezout 2 p hgcd2
        change (2 : Int) * s + (p : Int) * t = 1 at hbez
        have hdvd2 : (p : Int) ∣ 2 * d := Int.dvd_of_emod_eq_zero h2d
        rcases hdvd2 with ⟨k, hk⟩
        have hdvd_d : (p : Int) ∣ d := by
          refine ⟨k * s + t * d, ?_⟩
          calc
            d = 1 * d := (Int.one_mul d).symm
            _ = ((2 : Int) * s + (p : Int) * t) * d := by rw [hbez]
            _ = (2 * d) * s + (p : Int) * (t * d) := by
                  rw [Int.add_mul]; congr 1 <;> ac_rfl
            _ = ((p : Int) * k) * s + (p : Int) * (t * d) := by rw [hk]
            _ = (p : Int) * (k * s + t * d) := by
                  rw [Int.mul_add, Int.mul_assoc]
        exact Int.emod_eq_zero_of_dvd hdvd_d
      · intro hd
        rw [Int.mul_emod, hd, Int.mul_zero, Int.zero_emod]
    exact ite_beq_zero_eq _ _ hiff
  rw [h2eq]
  -- Step 2: Count nonzero-det pairs for each fixed `(a, b) ∈ [0, p)^2`.
  have hrow_a_pos : ∀ a b : Nat, 0 < a → a < p → b < p →
      sumNat p (fun ap => sumNat p (fun bp => zmNonzeroDetInd p a b ap bp)) = p * (p - 1) := by
    intro a b ha0 hap _
    have hinner : ∀ ap : Nat,
        sumNat p (fun bp => zmNonzeroDetInd p a b ap bp) = p - 1 := by
      intro ap
      have hcomp :
          sumNat p (fun bp => zmNonzeroDetInd p a b ap bp) +
            sumNat p (fun bp =>
              if (((a : Int) * (bp : Int) - ((ap * b : Nat) : Int)) % (p : Int)) == 0
              then 1 else 0) = p := by
        rw [← sumNat_add]
        have h1 :
            sumNat p (fun bp =>
              zmNonzeroDetInd p a b ap bp +
                (if (((a : Int) * (bp : Int) - ((ap * b : Nat) : Int)) % (p : Int)) == 0
                then 1 else 0)) =
            sumNat p (fun _ => 1) := by
          refine sumNat_congr p _ _ (fun bp _ => ?_)
          unfold zmNonzeroDetInd
          have hneg :
              ((ap : Int) * (b : Int) - (a : Int) * (bp : Int)) % (p : Int) = 0 ↔
              ((a : Int) * (bp : Int) - ((ap * b : Nat) : Int)) % (p : Int) = 0 := by
            have heq : (a : Int) * (bp : Int) - ((ap * b : Nat) : Int) =
                - ((ap : Int) * (b : Int) - (a : Int) * (bp : Int)) := by
              rw [Int.natCast_mul]; omega
            rw [heq]
            constructor
            · intro h; rcases Int.dvd_of_emod_eq_zero h with ⟨k, hk⟩
              exact Int.emod_eq_zero_of_dvd ⟨-k, by rw [Int.mul_neg, ← hk]⟩
            · intro h; rcases Int.dvd_of_emod_eq_zero h with ⟨k, hk⟩
              have h2 : (ap : Int) * (b : Int) - (a : Int) * (bp : Int) = (p : Int) * (-k) := by
                rw [Int.mul_neg]; omega
              exact Int.emod_eq_zero_of_dvd ⟨-k, h2⟩
          exact ite_beq_zero_comp_add _ _ hneg
        rw [h1, sumNat_const, Nat.mul_one]
      have huniq := linear_cong_unique_prime p a (ap * b) hp ha0 hap
      omega
    rw [sumNat_congr p _ (fun _ => p - 1) (fun ap _ => hinner ap), sumNat_const]
  have hrow_a0_b_pos : ∀ b : Nat, 0 < b → b < p →
      sumNat p (fun ap => sumNat p (fun bp => zmNonzeroDetInd p 0 b ap bp)) = p * (p - 1) := by
    intro b hb0 hbp
    have hinner : ∀ ap : Nat,
        sumNat p (fun bp => zmNonzeroDetInd p 0 b ap bp) =
          if (((b : Int) * (ap : Int) - ((0 : Nat) : Int)) % (p : Int)) == 0 then 0 else p := by
      intro ap
      have hcongr :
          sumNat p (fun bp => zmNonzeroDetInd p 0 b ap bp) =
          sumNat p (fun _ =>
            if (((b : Int) * (ap : Int) - ((0 : Nat) : Int)) % (p : Int)) == 0 then 0 else 1) := by
        refine sumNat_congr p _ _ (fun bp _ => ?_)
        unfold zmNonzeroDetInd
        have heq : (ap : Int) * (b : Int) - ((0 : Nat) : Int) * (bp : Int) =
            (b : Int) * (ap : Int) - ((0 : Nat) : Int) := by
          change (ap : Int) * (b : Int) - 0 * (bp : Int) = (b : Int) * (ap : Int) - 0
          rw [Int.zero_mul, Int.mul_comm]
        rw [heq]
      rw [hcongr, sumNat_const]
      split <;> simp
    rw [sumNat_congr p _ _ (fun ap _ => hinner ap)]
    have hcomp :
        sumNat p (fun ap =>
          if (((b : Int) * (ap : Int) - ((0 : Nat) : Int)) % (p : Int)) == 0 then 0 else p) +
        p * sumNat p (fun ap =>
          if (((b : Int) * (ap : Int) - ((0 : Nat) : Int)) % (p : Int)) == 0 then 1 else 0) =
          p * p := by
      rw [← sumNat_mul_left, ← sumNat_add]
      have h1 :
          sumNat p (fun ap =>
            (if (((b : Int) * (ap : Int) - ((0 : Nat) : Int)) % (p : Int)) == 0 then 0 else p) +
              p * (if (((b : Int) * (ap : Int) - ((0 : Nat) : Int)) % (p : Int)) == 0
                then 1 else 0)) =
          sumNat p (fun _ => p) := by
        refine sumNat_congr p _ _ (fun ap _ => by split <;> simp)
      rw [h1, sumNat_const]
    have huniq := linear_cong_unique_prime p b 0 hp hb0 hbp
    rw [huniq, Nat.mul_one] at hcomp
    have hmul : p * (p - 1) + p = p * p := by
      have hp1 : 1 ≤ p := by have := hp.1; omega
      calc
        p * (p - 1) + p = p * (p - 1) + p * 1 := by rw [Nat.mul_one]
        _ = p * (p - 1 + 1) := (Nat.mul_add p (p - 1) 1).symm
        _ = p * p := by rw [Nat.sub_add_cancel hp1]
    omega
  have hrow_00 :
      sumNat p (fun ap => sumNat p (fun bp => zmNonzeroDetInd p 0 0 ap bp)) = 0 := by
    have h0 : ∀ ap bp, zmNonzeroDetInd p 0 0 ap bp = 0 := by
      intro ap bp; unfold zmNonzeroDetInd; simp
    rw [sumNat_congr p _ (fun _ => 0) (fun ap _ => by
      rw [sumNat_congr p _ (fun _ => 0) (fun bp _ => h0 ap bp), sumNat_const]; simp),
      sumNat_const]
    simp
  unfold zmNonzeroDetPairs
  have hp_pos : 0 < p := by have := hp.1; omega
  rw [show p = (p - 1) + 1 by omega, sumNat_succ_shift (p - 1)]
  have h_a0 :
      sumNat ((p - 1) + 1) (fun b =>
        sumNat ((p - 1) + 1) (fun ap => sumNat ((p - 1) + 1) (fun bp =>
          zmNonzeroDetInd ((p - 1) + 1) 0 b ap bp))) = (p - 1) * (p * (p - 1)) := by
    rw [sumNat_succ_shift (p - 1), show (p - 1) + 1 = p by omega, hrow_00, Nat.zero_add]
    rw [sumNat_congr (p - 1) _ (fun _ => p * (p - 1))
      (fun b hb => hrow_a0_b_pos (b + 1) (by omega) (by omega)), sumNat_const]
  have h_apos :
      sumNat (p - 1) (fun a =>
        sumNat ((p - 1) + 1) (fun b =>
          sumNat ((p - 1) + 1) (fun ap => sumNat ((p - 1) + 1) (fun bp =>
            zmNonzeroDetInd ((p - 1) + 1) (a + 1) b ap bp)))) =
      (p - 1) * (p * (p * (p - 1))) := by
    rw [show (p - 1) + 1 = p by omega]
    rw [sumNat_congr (p - 1) _ (fun _ => p * (p * (p - 1))) (fun a ha => by
      rw [sumNat_congr p _ (fun _ => p * (p - 1))
        (fun b hb => hrow_a_pos (a + 1) b (by omega) (by omega) hb), sumNat_const]),
      sumNat_const]
  rw [h_a0, h_apos, show p - 1 + 1 = p by omega]
  have hfactor : (p - 1) * (p * (p - 1)) + (p - 1) * (p * (p * (p - 1))) =
      p * (p - 1) * (p * p - 1) := by
    have h1 : (p - 1) * (p * (p - 1)) + (p - 1) * (p * (p * (p - 1))) =
        p * (p - 1) * ((p - 1) * (p + 1)) := by
      have ha : (p - 1) * (p * (p - 1)) = p * (p - 1) * ((p - 1) * 1) := by
        rw [Nat.mul_one]; ac_rfl
      have hb : (p - 1) * (p * (p * (p - 1))) = p * (p - 1) * ((p - 1) * p) := by ac_rfl
      rw [ha, hb, ← Nat.mul_add, ← Nat.mul_add, show 1 + p = p + 1 by omega]
    have h2 : (p - 1) * (p + 1) = p * p - 1 := by
      have hp1 : 1 ≤ p := by omega
      have hmul : (p - 1) * (p + 1) + 1 = p * p := by
        calc
          (p - 1) * (p + 1) + 1 = (p - 1) * p + (p - 1) * 1 + 1 := by rw [Nat.mul_add]
          _ = (p - 1) * p + p := by rw [Nat.mul_one, Nat.add_assoc, Nat.sub_add_cancel hp1]
          _ = (p - 1) * p + 1 * p := by rw [Nat.one_mul]
          _ = (p - 1 + 1) * p := (Nat.add_mul (p - 1) 1 p).symm
          _ = p * p := by rw [Nat.sub_add_cancel hp1]
      omega
    rw [h1, h2]
  exact hfactor

/-- Concrete certified non-commuting pair counts for `q = 2, 3, 4, 5` (matching exact
    cyclotomic and dual-prime calculations). -/
theorem zqNoncommPairs_small_exact :
    zqNoncommPairs 2 = 0 ∧
    zqNoncommPairs 3 = 48 ∧
    zqNoncommPairs 4 = 96 ∧
    zqNoncommPairs 5 = 480 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hp3 : IsPrimeNat 3 := ⟨by decide, fun d hd => by
      have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
      · rcases hd with ⟨k, hk⟩; omega
      · exact Or.inl rfl
      · rcases hd with ⟨k, hk⟩; omega
      · exact Or.inr rfl⟩
    rw [zqNoncommPairs_odd_prime_eq 3 hp3 rfl]
  · rw [show (4 : Nat) = 2 * 2 by rfl, zqNoncommPairs_even_lift 2]
    decide
  · have hp5 : IsPrimeNat 5 := ⟨by decide, fun d hd => by
      have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hd with ⟨k, hk⟩; omega
      · exact Or.inl rfl
      · rcases hd with ⟨k, hk⟩; omega
      · rcases hd with ⟨k, hk⟩; omega
      · rcases hd with ⟨k, hk⟩; omega
      · exact Or.inr rfl⟩
    rw [zqNoncommPairs_odd_prime_eq 5 hp5 rfl]

/-- **Universal Composite Prime-Square Obstruction Refuting Naive `q(q-1)(q^2-1)`**:
    For every odd prime `p`, the composite odd modulus `q = p^2` has strictly fewer
    non-commuting pairs than the naive prime formula `q*(q-1)*(q^2-1)` because zero-divisor
    multiples `(a, b) = (p, 0)` collapse `p^3` pairs `(a', b')` (exceeding `p^2`). -/
theorem zqNoncommPairs_prime_sq_lt_naive (p : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    zqNoncommPairs (p * p) < (p * p) * (p * p - 1) * (p * p * (p * p) - 1) := by
  let q := p * p
  change zqNoncommPairs q < q * (q - 1) * (q * q - 1)
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq9 : 9 ≤ q := Nat.mul_le_mul hp3 hp3
  have hexist_sol_coprime : ∀ u c : Nat, Nat.gcd u q = 1 →
      ∃ x : Nat, x < q ∧ ((u : Int) * (x : Int) - (c : Int)) % (q : Int) = 0 := by
    intro u c hgcd
    obtain ⟨s, t, hbez⟩ := coprime_bezout u q hgcd
    let xInt : Int := ((c : Int) * s) % (q : Int)
    have hxnn : 0 ≤ xInt := Int.emod_nonneg _ (by omega)
    have hxlt : xInt < (q : Int) := Int.emod_lt_of_pos _ (by omega)
    refine ⟨xInt.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hxnn]
    have hmul : ((u : Int) * s) % (q : Int) = 1 % (q : Int) := by
      have heq : (u : Int) * s = 1 - (q : Int) * t := by omega
      rw [heq, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    have h1 : ((u : Int) * xInt) % (q : Int) = ((c : Int) * ((u : Int) * s)) % (q : Int) := by
      dsimp only [xInt]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      congr 1; ac_rfl
    rw [Int.sub_emod, h1, Int.mul_emod (c : Int), hmul, ← Int.mul_emod, Int.mul_one,
      Int.sub_self, Int.zero_emod]
  have hgcd_of_not_dvd : ∀ u : Nat, ¬ (p ∣ u) → Nat.gcd u q = 1 := by
    intro u hndvd
    have hd : Nat.gcd u q ∣ p * p := Nat.gcd_dvd_right u (p * p)
    have hdu : Nat.gcd u q ∣ u := Nat.gcd_dvd_left u (p * p)
    by_cases h1 : Nat.gcd u q = 1
    · exact h1
    · -- Any divisor `d > 1` of `p * p` must be divisible by `p` (since `p` is prime)!
      have hge2 : 2 ≤ Nat.gcd u q := by
        have hpos : 0 < Nat.gcd u q := Nat.gcd_pos_of_pos_right u (by omega)
        omega
      -- Let `g = Nat.gcd (Nat.gcd u q) p`. Since `p` is prime, `g = 1 ∨ g = p`.
      have hgp : Nat.gcd (Nat.gcd u q) p ∣ p := Nat.gcd_dvd_right _ p
      rcases hp.2 _ hgp with hg1 | hgp_eq
      · -- If `gcd(d, p) = 1` and `d ∣ p * p`, then `d ∣ p`, contradiction!
        obtain ⟨s, t, hbez⟩ := coprime_bezout (Nat.gcd u q) p hg1
        rcases hd with ⟨k, hk⟩
        have hdvd_p : (Nat.gcd u q : Int) ∣ (p : Int) := by
          refine ⟨(p : Int) * s + (k : Int) * t, ?_⟩
          have hki : (p : Int) * (p : Int) = (Nat.gcd u q : Int) * (k : Int) := by
            rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
          calc
            (p : Int) = 1 * (p : Int) := (Int.one_mul _).symm
            _ = ((Nat.gcd u q : Int) * s + (p : Int) * t) * (p : Int) := by rw [hbez]
            _ = (Nat.gcd u q : Int) * ((p : Int) * s) + ((p : Int) * (p : Int)) * t := by
                  rw [Int.add_mul]; congr 1 <;> ac_rfl
            _ = (Nat.gcd u q : Int) * ((p : Int) * s) + (Nat.gcd u q : Int) * ((k : Int) * t) := by
                  rw [hki, Int.mul_assoc]
            _ = _ := (Int.mul_add _ _ _).symm
        rcases hdvd_p with ⟨r, hr⟩
        have hr_nn : 0 ≤ r := by
          by_cases hnn : 0 ≤ r
          · exact hnn
          · have hle : r ≤ -1 := by omega
            have := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (Nat.gcd u q : Int))
            omega
        have hd_nat_p : Nat.gcd u q ∣ p := ⟨r.toNat, by
          have : ((Nat.gcd u q * r.toNat : Nat) : Int) = (p : Int) := by
            rw [Int.natCast_mul, Int.toNat_of_nonneg hr_nn, ← hr]
          exact (Int.ofNat.inj this).symm⟩
        rcases hp.2 _ hd_nat_p with h1' | hpeq
        · omega
        · rw [hpeq] at hdu; exact absurd hdu hndvd
      · have hp_dvd_d : p ∣ Nat.gcd u q := by
          rw [← hgp_eq]
          exact Nat.gcd_dvd_left (Nat.gcd u q) p
        exact absurd (Nat.dvd_trans hp_dvd_d hdu) hndvd
  have hsum_le_sub1 : ∀ f : Nat → Nat, (∀ x, x < q → f x ≤ 1) →
      (∃ x0, x0 < q ∧ f x0 = 0) → sumNat q f ≤ q - 1 := by
    intro f hle ⟨x0, hx0, hfx0⟩
    have hle_ind : sumNat q f ≤ sumNat q (fun x => if x = x0 then 0 else 1) := by
      refine sumNat_le_sumNat q _ _ (fun x hx => ?_)
      by_cases hxeq : x = x0
      · subst hxeq; simp [hfx0]
      · simp [hxeq, hle x hx]
    have hsum_ind :
        sumNat q (fun x => if x = x0 then 0 else 1) +
          sumNat q (fun x => if x = x0 then 1 else 0) = q := by
      rw [← sumNat_add]
      have h1 : sumNat q (fun x => (if x = x0 then 0 else 1) + (if x = x0 then 1 else 0)) =
          sumNat q (fun _ => 1) := by
        refine sumNat_congr q _ _ (fun x _ => by split <;> simp)
      rw [h1, sumNat_const, Nat.mul_one]
    have hdelta := sumInt_delta q x0 hx0 1
    have hcast :
        sumInt q (fun x => if x = x0 then (1 : Int) else 0) =
          ((sumNat q (fun x => if x = x0 then 1 else 0) : Nat) : Int) := by
      rw [← sumInt_ofNat]
      refine sumInt_congr q _ _ (fun x _ => by split <;> rfl)
    rw [hcast] at hdelta
    have h1 := Int.ofNat.inj hdelta
    omega
  have hind_le_one : ∀ a b ap bp, zqNoncommInd q a b ap bp ≤ 1 := by
    intro a b ap bp; unfold zqNoncommInd; split <;> decide
  have hslice_le : ∀ a b : Nat, a < q → b < q →
      sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q a b ap bp)) ≤ q * (q - 1) := by
    intro a b ha hb
    by_cases hpa : p ∣ a
    · by_cases hpb : p ∣ b
      · -- Both `p ∣ a` and `p ∣ b`: split on `a = 0` versus `a = p * a0` with `0 < a0 < p`.
        rcases hpa with ⟨a0, ha0⟩
        rcases hpb with ⟨b0, hb0⟩
        by_cases ha0z : a0 = 0
        · -- `a = 0`: `ap = 0` gives `det = 0` for all `bp < q`.
          have ha_zero : a = 0 := by rw [ha0z, Nat.mul_zero] at ha0; exact ha0
          subst ha_zero
          have h0 : sumNat q (fun bp => zqNoncommInd q 0 b 0 bp) = 0 := by
            rw [sumNat_congr q _ (fun _ => 0) (fun bp _ => by unfold zqNoncommInd; simp),
              sumNat_const]; simp
          rw [show q = (q - 1) + 1 by omega, sumNat_succ_shift (q - 1),
            show (q - 1) + 1 = q by omega, h0, Nat.zero_add]
          have hle_each : ∀ ap, ap < q - 1 →
              sumNat q (fun bp => zqNoncommInd q 0 b (ap + 1) bp) ≤ q := by
            intro ap _
            have h1 := sumNat_le_sumNat q _ (fun _ => 1) (fun bp _ => hind_le_one 0 b (ap + 1) bp)
            rw [sumNat_const, Nat.mul_one] at h1; exact h1
          have htot := sumNat_le_sumNat (q - 1) _ (fun _ => q) hle_each
          rw [sumNat_const, Nat.mul_comm] at htot; exact htot
        · -- `0 < a0 < p`: for EACH `ap < q`, `a0` is invertible mod `p`, so there is `bp < p < q`
          -- with `p ∣ (ap * b0 - a0 * bp)`, hence `p^2 ∣ (ap * (p*b0) - (p*a0) * bp)`!
          have ha0_lt : a0 < p := by
            by_cases hlt : a0 < p
            · exact hlt
            · have h1 : p * p ≤ p * a0 := Nat.mul_le_mul_left p (by omega)
              omega
          have hper_ap : ∀ ap, ap < q →
              sumNat q (fun bp => zqNoncommInd q a b ap bp) ≤ q - 1 := by
            intro ap _
            refine hsum_le_sub1 (fun bp => zqNoncommInd q a b ap bp)
              (fun bp _ => hind_le_one a b ap bp) ?_
            have hgcd_a0 : Nat.gcd a0 p = 1 := by
              rcases hp.2 (Nat.gcd a0 p) (Nat.gcd_dvd_right a0 p) with h1 | hpeq
              · exact h1
              · have := Nat.gcd_le_left p (by omega : 0 < a0); omega
            obtain ⟨s, t, hbez⟩ := coprime_bezout a0 p hgcd_a0
            let bpInt : Int := (((ap * b0 : Nat) : Int) * s) % (p : Int)
            have hnn : 0 ≤ bpInt := Int.emod_nonneg _ (by omega)
            have hlt : bpInt < (p : Int) := Int.emod_lt_of_pos _ (by omega)
            have hpq : p ≤ q := Nat.le_mul_of_pos_left p (by omega)
            refine ⟨bpInt.toNat, by omega, ?_⟩
            unfold zqNoncommInd
            have hzero_mod :
                (2 * ((ap : Int) * (b : Int) - (a : Int) * (bpInt.toNat : Int))) % (q : Int) =
                  0 := by
              rw [Int.toNat_of_nonneg hnn]
              have hdvd_p : (p : Int) ∣ ((ap : Int) * (b0 : Int) - (a0 : Int) * bpInt) := by
                have hmul : ((a0 : Int) * s) % (p : Int) = 1 % (p : Int) := by
                  have heq : (a0 : Int) * s = 1 - (p : Int) * t := by omega
                  rw [heq, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
                have hrem : ((ap : Int) * (b0 : Int) - (a0 : Int) * bpInt) % (p : Int) = 0 := by
                  have h1 : ((a0 : Int) * bpInt) % (p : Int) =
                      (((ap * b0 : Nat) : Int) * ((a0 : Int) * s)) % (p : Int) := by
                    dsimp only [bpInt]
                    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
                    congr 1; ac_rfl
                  rw [Int.sub_emod, h1, Int.mul_emod ((ap * b0 : Nat) : Int), hmul,
                    ← Int.mul_emod, Int.mul_one,
                    Int.natCast_mul, Int.sub_self, Int.zero_emod]
                exact Int.dvd_of_emod_eq_zero hrem
              rcases hdvd_p with ⟨k, hk⟩
              have hdvd_q : (q : Int) ∣
                  2 * ((ap : Int) * (b : Int) - (a : Int) * bpInt) := by
                refine ⟨2 * k, ?_⟩
                have hai : (a : Int) = (p : Int) * (a0 : Int) := by rw [ha0, Int.natCast_mul]
                have hbi : (b : Int) = (p : Int) * (b0 : Int) := by rw [hb0, Int.natCast_mul]
                have hqi : (q : Int) = (p : Int) * (p : Int) := by rw [Int.natCast_mul]
                rw [hai, hbi, hqi]
                have hfac : (ap : Int) * ((p : Int) * (b0 : Int)) -
                    ((p : Int) * (a0 : Int)) * bpInt =
                    (p : Int) * ((ap : Int) * (b0 : Int) - (a0 : Int) * bpInt) := by
                  rw [Int.mul_sub]; congr 1 <;> ac_rfl
                rw [hfac, hk]
                ac_rfl
              exact Int.emod_eq_zero_of_dvd hdvd_q
            rw [hzero_mod]; rfl
          have htot := sumNat_le_sumNat q _ (fun _ => q - 1) hper_ap
          rw [sumNat_const] at htot; exact htot
      · -- `¬ (p ∣ b)`: `gcd(b, q) = 1`; swap summation order of `ap` and `bp`!
        have hswap : ∀ f : Nat → Nat → Nat,
            sumNat q (fun ap => sumNat q (fun bp => f ap bp)) =
              sumNat q (fun bp => sumNat q (fun ap => f ap bp)) := by
          intro f
          have hgen : ∀ n m : Nat,
              sumNat n (fun i => sumNat m (fun j => f i j)) =
                sumNat m (fun j => sumNat n (fun i => f i j)) := by
            intro n m
            induction n with
            | zero => simp [sumNat, sumNat_const]
            | succ r ihr =>
              rw [sumNat, ihr, ← sumNat_add]
              exact sumNat_congr m _ _ (fun j _ => by simp [sumNat])
          exact hgen q q
        rw [hswap]
        have hper_bp : ∀ bp, bp < q →
            sumNat q (fun ap => zqNoncommInd q a b ap bp) ≤ q - 1 := by
          intro bp _
          refine hsum_le_sub1 (fun ap => zqNoncommInd q a b ap bp)
            (fun ap _ => hind_le_one a b ap bp) ?_
          obtain ⟨ap0, hap0, hsol⟩ := hexist_sol_coprime b (a * bp) (hgcd_of_not_dvd b hpb)
          refine ⟨ap0, hap0, ?_⟩
          unfold zqNoncommInd
          have hzero :
              (2 * ((ap0 : Int) * (b : Int) - (a : Int) * (bp : Int))) % (q : Int) = 0 := by
            have heq : (ap0 : Int) * (b : Int) - (a : Int) * (bp : Int) =
                (b : Int) * (ap0 : Int) - ((a * bp : Nat) : Int) := by
              rw [Int.natCast_mul, Int.mul_comm (ap0 : Int)]
            rw [heq, Int.mul_emod, hsol, Int.mul_zero, Int.zero_emod]
          simp [hzero]
        have htot := sumNat_le_sumNat q _ (fun _ => q - 1) hper_bp
        rw [sumNat_const] at htot; exact htot
    · -- `¬ (p ∣ a)`: `gcd(a, q) = 1`, so for each `ap < q` there is `bp < q` with `det = 0`.
      have hper_ap : ∀ ap, ap < q →
          sumNat q (fun bp => zqNoncommInd q a b ap bp) ≤ q - 1 := by
        intro ap _
        refine hsum_le_sub1 (fun bp => zqNoncommInd q a b ap bp)
          (fun bp _ => hind_le_one a b ap bp) ?_
        obtain ⟨bp0, hbp0, hsol⟩ := hexist_sol_coprime a (ap * b) (hgcd_of_not_dvd a hpa)
        refine ⟨bp0, hbp0, ?_⟩
        unfold zqNoncommInd
        have hzero : (2 * ((ap : Int) * (b : Int) - (a : Int) * (bp0 : Int))) % (q : Int) = 0 := by
          have hdvd : (q : Int) ∣ (a : Int) * (bp0 : Int) - ((ap * b : Nat) : Int) :=
            Int.dvd_of_emod_eq_zero hsol
          rcases hdvd with ⟨k, hk⟩
          have heq : 2 * ((ap : Int) * (b : Int) - (a : Int) * (bp0 : Int)) =
              (q : Int) * (-2 * k) := by
            rw [Int.natCast_mul] at hk
            have h1 : (ap : Int) * (b : Int) - (a : Int) * (bp0 : Int) = -((q : Int) * k) := by
              omega
            rw [h1, Int.mul_neg, Int.neg_mul, ← Int.mul_assoc, Int.mul_comm (2 : Int) (q : Int),
              Int.mul_assoc, ← Int.mul_neg]
          exact Int.emod_eq_zero_of_dvd ⟨-2 * k, heq⟩
        simp [hzero]
      have htot := sumNat_le_sumNat q _ (fun _ => q - 1) hper_ap
      rw [sumNat_const] at htot; exact htot
  -- Step 2: Strict defect at `(a, b) = (p, 0)`: `bp = 0` and `bp = p` both vanish mod `p^2`.
  have hslice_p0 :
      sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q p 0 ap bp)) < q * (q - 1) := by
    have hinner : ∀ ap, ap < q → sumNat q (fun bp => zqNoncommInd q p 0 ap bp) ≤ q - 2 := by
      intro ap _
      have hz0 : zqNoncommInd q p 0 ap 0 = 0 := by unfold zqNoncommInd; simp
      have hzp : zqNoncommInd q p 0 ap p = 0 := by
        unfold zqNoncommInd
        have hrem :
            (2 * ((ap : Int) * ((0 : Nat) : Int) - (p : Int) * (p : Int))) % (q : Int) = 0 := by
          have hqi : (q : Int) = (p : Int) * (p : Int) := by rw [Int.natCast_mul]
          change (2 * ((ap : Int) * 0 - (p : Int) * (p : Int))) % (q : Int) = 0
          rw [Int.mul_zero, Int.zero_sub, hqi]
          exact Int.emod_eq_zero_of_dvd ⟨-2, by omega⟩
        rw [hrem]; rfl
      have hle_ind :
          sumNat q (fun bp => zqNoncommInd q p 0 ap bp) ≤
          sumNat q (fun bp => if bp = 0 ∨ bp = p then 0 else 1) := by
        refine sumNat_le_sumNat q _ _ (fun bp hbp => ?_)
        by_cases h0 : bp = 0
        · subst h0; simp [hz0]
        · by_cases hp' : bp = p
          · subst hp'; simp [hzp]
          · simp [h0, hp', hind_le_one p 0 ap bp]
      have hsum_ind :
          sumNat q (fun bp => if bp = 0 ∨ bp = p then 0 else 1) +
          sumNat q (fun bp => if bp = 0 then 1 else 0) +
          sumNat q (fun bp => if bp = p then 1 else 0) = q := by
        rw [← sumNat_add, ← sumNat_add]
        have h1 :
            sumNat q (fun bp =>
              (if bp = 0 ∨ bp = p then 0 else 1) + (if bp = 0 then 1 else 0) +
                (if bp = p then 1 else 0)) = sumNat q (fun _ => 1) := by
          refine sumNat_congr q _ _ (fun bp _ => ?_)
          by_cases h0 : bp = 0
          · subst h0; simp [show (0 : Nat) ≠ p by omega]
          · by_cases hp' : bp = p
            · subst hp'; simp [h0]
            · simp [h0, hp']
        rw [h1, sumNat_const, Nat.mul_one]
      have hd0 : sumNat q (fun bp => if bp = 0 then 1 else 0) = 1 := by
        have h := sumInt_delta q 0 (by omega) 1
        have hc : sumInt q (fun bp => if bp = 0 then (1 : Int) else 0) =
            ((sumNat q (fun bp => if bp = 0 then 1 else 0) : Nat) : Int) := by
          rw [← sumInt_ofNat]; exact sumInt_congr q _ _ (fun bp _ => by split <;> rfl)
        rw [hc] at h; exact Int.ofNat.inj h
      have hdp : sumNat q (fun bp => if bp = p then 1 else 0) = 1 := by
        have hplt : p < q := by
          have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        have h := sumInt_delta q p hplt 1
        have hc : sumInt q (fun bp => if bp = p then (1 : Int) else 0) =
            ((sumNat q (fun bp => if bp = p then 1 else 0) : Nat) : Int) := by
          rw [← sumInt_ofNat]; exact sumInt_congr q _ _ (fun bp _ => by split <;> rfl)
        rw [hc] at h; exact Int.ofNat.inj h
      omega
    have htot := sumNat_le_sumNat q _ (fun _ => q - 2) hinner
    rw [sumNat_const] at htot
    have hlt : q * (q - 2) < q * (q - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  -- Step 3: Combine `slice(0, 0) = 0`, `slice(p, 0) < q*(q-1)`, and `slice(a, b) ≤ q*(q-1)`!
  have hslice_00 :
      sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q 0 0 ap bp)) = 0 := by
    rw [sumNat_congr q _ (fun _ => 0) (fun ap _ => by
      rw [sumNat_congr q _ (fun _ => 0) (fun bp _ => by unfold zqNoncommInd; simp),
        sumNat_const]; simp), sumNat_const]
    simp
  have hrow_a0 :
      sumNat q (fun b => sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q 0 b ap bp))) ≤
      (q - 1) * (q * (q - 1)) := by
    rw [show q = (q - 1) + 1 by omega, sumNat_succ_shift (q - 1),
      show (q - 1) + 1 = q by omega, hslice_00, Nat.zero_add]
    have h1 := sumNat_le_sumNat (q - 1) _ (fun _ => q * (q - 1))
      (fun b hb => hslice_le 0 (b + 1) (by omega) (by omega))
    rw [sumNat_const] at h1; exact h1
  have hrow_ap :
      sumNat q (fun b => sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q p b ap bp))) <
      q * (q * (q - 1)) := by
    rw [show q = (q - 1) + 1 by omega, sumNat_succ_shift (q - 1),
      show (q - 1) + 1 = q by omega]
    have hrest := sumNat_le_sumNat (q - 1) _ (fun _ => q * (q - 1))
      (fun b hb => hslice_le p (b + 1) (by
        have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega) (by omega))
    rw [sumNat_const] at hrest
    have hmul : q * (q - 1) + (q - 1) * (q * (q - 1)) = q * (q * (q - 1)) := by
      calc
        q * (q - 1) + (q - 1) * (q * (q - 1))
          = 1 * (q * (q - 1)) + (q - 1) * (q * (q - 1)) := by rw [Nat.one_mul]
        _ = (1 + (q - 1)) * (q * (q - 1)) := (Nat.add_mul 1 (q - 1) _).symm
        _ = q * (q * (q - 1)) := by rw [show 1 + (q - 1) = q by omega]
    omega
  have hrow_any : ∀ a, a < q →
      sumNat q (fun b => sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q a b ap bp))) ≤
      q * (q * (q - 1)) := by
    intro a ha
    have h1 := sumNat_le_sumNat q _ (fun _ => q * (q - 1)) (fun b hb => hslice_le a b ha hb)
    rw [sumNat_const] at h1; exact h1
  have hsum_strict : ∀ n i0 : Nat, ∀ f g : Nat → Nat, i0 < n →
      (∀ i, i < n → f i ≤ g i) → f i0 < g i0 → sumNat n f < sumNat n g := by
    intro n i0 f g hi0 hle hlt
    induction n with
    | zero => omega
    | succ r ih =>
      simp only [sumNat]
      by_cases heq : i0 = r
      · subst heq
        have h1 := sumNat_le_sumNat i0 f g (fun i hi => hle i (by omega))
        omega
      · have h1 := ih (by omega) (fun i hi => hle i (by omega))
        have h2 := hle r (Nat.lt_succ_self r)
        omega
  unfold zqNoncommPairs
  rw [show q = (q - 1) + 1 by omega, sumNat_succ_shift (q - 1),
    show (q - 1) + 1 = q by omega]
  have hp_lt_q : p < q := by
    have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have htail_lt :
      sumNat (q - 1) (fun a =>
        sumNat q (fun b =>
          sumNat q (fun ap => sumNat q (fun bp => zqNoncommInd q (a + 1) b ap bp)))) <
      (q - 1) * (q * (q * (q - 1))) := by
    rw [← sumNat_const (q - 1) (q * (q * (q - 1)))]
    refine hsum_strict (q - 1) (p - 1) _ _ (by omega)
      (fun a ha => hrow_any (a + 1) (by omega)) ?_
    have heq : (p - 1) + 1 = p := by omega
    rw [heq]
    exact hrow_ap
  have hfactor : (q - 1) * (q * (q - 1)) + (q - 1) * (q * (q * (q - 1))) =
      q * (q - 1) * (q * q - 1) := by
    have h1 : (q - 1) * (q * (q - 1)) + (q - 1) * (q * (q * (q - 1))) =
        q * (q - 1) * ((q - 1) * (q + 1)) := by
      have ha : (q - 1) * (q * (q - 1)) = q * (q - 1) * ((q - 1) * 1) := by
        rw [Nat.mul_one]; ac_rfl
      have hb : (q - 1) * (q * (q * (q - 1))) = q * (q - 1) * ((q - 1) * q) := by ac_rfl
      rw [ha, hb, ← Nat.mul_add, ← Nat.mul_add, show 1 + q = q + 1 by omega]
    have h2 : (q - 1) * (q + 1) = q * q - 1 := by
      have hmul : (q - 1) * (q + 1) + 1 = q * q := by
        calc
          (q - 1) * (q + 1) + 1 = (q - 1) * q + (q - 1) * 1 + 1 := by rw [Nat.mul_add]
          _ = (q - 1) * q + q := by rw [Nat.mul_one, Nat.add_assoc, Nat.sub_add_cancel (by omega)]
          _ = (q - 1) * q + 1 * q := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * q := (Nat.add_mul (q - 1) 1 q).symm
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [h1, h2]
  omega

end Papers.real_clifford_fierz_crossing.CliffordZqWeylHeisenberg

