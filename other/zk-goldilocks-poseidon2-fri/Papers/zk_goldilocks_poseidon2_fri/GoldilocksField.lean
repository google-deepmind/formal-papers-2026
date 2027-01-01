/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

/-!
# Goldilocks Prime Field Formal Specification (`F_{pGl}`)

Zero-Mathlib Lean 4.36.0 formalization of the ZK-STARK Goldilocks prime field:
  `pGl = 2^64 - 2^32 + 1 = 18446744069414584321`
  `EPS  = 2^32 - 1        = 4294967295`

Establishes:
  1. Exact golden-ratio folding identities (`2^64 = pGl + EPS`, `2^64 ≡ EPS`,
     `2^96 ≡ -1`, `2^192 ≡ 1` mod `pGl`).
  2. Exact 128-bit single-carry fast-fold reduction (`reduce128` & signed
     `(lo + hi_lo * EPS - hi_hi) mod pGl`), proved bit-exact equal to `x % pGl`
     for ALL `0 ≤ x < 2^128` with tight single-carry overflow bound `< pGl`.
  3. Canonical field ring operations (`glAdd`, `glSub`, `glNeg`, `glMul`, `glPow`,
     `glInv`) and all commutative ring axioms.
  4. 2-adic FFT subgroup divisibility (`pGl - 1 = 2^32 * EPS`, exact `2^32`-th
     primitive root of unity `OMEGA32`, and exact Bezout witness for `gcd(7, pGl - 1) = 1`).
  5. Complete zero-Mathlib Euler totient theorem, Lucas primality certificate for the
     Fermat-prime tower `{3, 5, 17, 257, 65537}` certifying **`IsPrime pGl`**,
     unconditional Fermat's Little Theorem over `F_{pGl}`, true field multiplicative
     inverses `glInv`, and integral-domain cancellation.
-/

public section

namespace Papers.zk_goldilocks_poseidon2_fri

/-- Goldilocks prime `pGl = 2^64 - 2^32 + 1`. -/
@[expose] def pGl : Nat := 18446744069414584321

/-- Golden epsilon `EPS = 2^32 - 1 = 2^64 - pGl`. -/
@[expose] def EPS : Nat := 4294967295

/-- `2^32`. -/
@[expose] def TWO32 : Nat := 4294967296

/-- `2^64`. -/
@[expose] def TWO64 : Nat := 18446744073709551616

/-- `2^96`. -/
@[expose] def TWO96 : Nat := 79228162514264337593543950336

/-- `2^128`. -/
@[expose] def TWO128 : Nat := 340282366920938463463374607431768211456

/-- Inverse exponent for the Poseidon2 `x^7` S-box: `7 * dInv = 1 + 4 * (pGl - 1)`. -/
@[expose] def dInv : Nat := 10540996611094048183

/-- Multiplicative inverse of `2` modulo `pGl`: `(pGl + 1) / 2`. -/
@[expose] def INV2 : Nat := 9223372034707292161

/-- Primitive generator of the multiplicative group `F_{pGl}^*`. -/
@[expose] def genGl : Nat := 7

/-- Primitive `2^32`-th root of unity in `F_{pGl}^*`: `7^EPS mod pGl`. -/
@[expose] def OMEGA32 : Nat := 1753635133440165772

/-- Non-recursive base-4 digit modular power (`a^d mod m` for `d < 4`). -/
@[expose] def modPow4Step (a d m : Nat) : Nat :=
  match d with
  | 0 => 1 % m
  | 1 => a % m
  | 2 => (a * a) % m
  | _ => ((a * a) % m * a) % m

/-- Branchless 4-bit radix-16 structural modular exponentiation (zero inner recursion). -/
@[expose] def modPow16 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    let hi := modPow16 fuel a (e / 16) m
    let h2 := (hi * hi) % m
    let h4 := (h2 * h2) % m
    let mid := (h4 * modPow4Step a ((e / 4) % 4) m) % m
    let m2 := (mid * mid) % m
    let m4 := (m2 * m2) % m
    (m4 * modPow4Step a (e % 4) m) % m

/-- Verifies a square-chain certificate `s_k = a^(2^k) mod m` in O(k) linear kernel work. -/
@[expose] def validSqChain (m : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | expected, s :: rest => (s == expected) && validSqChain m ((s * s) % m) rest

/-- Evaluates `a^e mod m` in O(|chain|) linear multiplications from a verified square chain. -/
@[expose] def evalSqChain (m : Nat) : Nat → List Nat → Nat
  | _, [] => 1 % m
  | e, s :: rest =>
    let tailVal := evalSqChain m (e / 2) rest
    if e % 2 == 1 then (s * tailVal) % m else tailVal

/-- Precomputed 64-step square chain `7^(2^k) mod pGl` for `k = 0..63`. -/
@[expose] def pow7SqChain : List Nat :=
  [7, 49, 2401, 5764801, 33232930569601, 3732854072722565977,
   11250886851934520606, 12159723539389677939, 1536671775522476176, 18371408314118145657,
   2431605942540367610, 6358221588783459004, 10083885515493449909, 15094611910849701842,
   18060412910171584788, 10529651373896570371, 11156834669773791359, 11840798296997857860,
   1447330804268045396, 15265864706138236984, 12990112920302977158, 16491641580159807679,
   17642952523097762870, 4419967652436713981, 7206579306846404579, 17869454728573311546,
   4919185416341570378, 14445320067108370181, 17666966662873528270, 5473358340599679662,
   4120449531758749877, 17380019310548783236, 12275445934081160404, 4756475762779100925,
   8312008622371998338, 3688660304411827445, 6534114114080170934, 12241777603010464820,
   6822456961749002749, 14740284407083446365, 14198376421529404772, 16372603252271478917,
   6094962593300533783, 12855798221536971597, 4570035464479216815, 13312966101283008305,
   17717521521350689785, 2579852125121816621, 5647278486080789199, 10087368686013698258,
   13705325519725492466, 16094056529116650251, 839801632116640137, 809314592928515922,
   17285123329644556226, 13607546115301327129, 8495382904317313497, 7711545778172399998,
   14653638268244293248, 4449853170003902284, 16684733269283358279, 10831206780798498119,
   8050641074587903850, 1066724758865801085]

/-- Binary modular exponentiation `a^e mod m` for arbitrary `e : Nat`. -/
@[expose] def modPow (a e m : Nat) : Nat :=
  if m ≤ 1 then 0
  else if e = 0 then 1
  else
    let half := modPow a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 1 then (sq * (a % m)) % m else sq
termination_by e
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

/-- Canonical modular normalization into `[0, pGl)`. -/
@[expose] def glNorm (x : Nat) : Nat := x % pGl

/-- Canonical Goldilocks addition. -/
@[expose] def glAdd (a b : Nat) : Nat := (a + b) % pGl

/-- Canonical Goldilocks additive negation. -/
@[expose] def glNeg (a : Nat) : Nat := (pGl - a % pGl) % pGl

/-- Canonical Goldilocks subtraction. -/
@[expose] def glSub (a b : Nat) : Nat := (a % pGl + (pGl - b % pGl)) % pGl

/-- Canonical Goldilocks multiplication. -/
@[expose] def glMul (a b : Nat) : Nat := (a * b) % pGl

/-- Canonical Goldilocks exponentiation via binary squaring. -/
@[expose] def glPow (a e : Nat) : Nat := modPow a e pGl

/-- Field multiplicative inverse via Fermat's Little Theorem (`a^(pGl - 2) mod pGl`). -/
@[expose] def glInv (a : Nat) : Nat := glPow a (pGl - 2)

/-- Hardware-exact single-carry 128-bit Goldilocks fast-fold reduction.
    Given `lo < 2^64`, `hi_lo < 2^32`, `hi_hi < 2^32` representing
    `x = lo + 2^64 * hi_lo + 2^96 * hi_hi`, computes `x % pGl` using
    at most one borrow and one carry (no second overflow possible). -/
@[expose] def reduce128 (lo hi_lo hi_hi : Nat) : Nat :=
  let s1 := if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi
  let t2 := hi_lo * EPS
  let sum := s1 + t2
  let s2 := if sum ≥ TWO64 then sum - TWO64 + EPS else sum
  if s2 ≥ pGl then s2 - pGl else s2

/-- 128-bit fast-fold reduction directly from a `Nat` input `x`. -/
@[expose] def reduce128OfNat (x : Nat) : Nat :=
  reduce128 (x % TWO64) ((x / TWO64) % TWO32) (x / TWO96)

/-- Signed golden-fold specification `(lo + hi_lo * EPS - hi_hi) mod pGl`. -/
@[expose] def reduce128Signed (lo hi_lo hi_hi : Nat) : Nat :=
  Int.toNat (((lo : Int) + (hi_lo : Int) * (EPS : Int) - (hi_hi : Int)) % (pGl : Int))

/-- Primitive `2^k`-th root of unity in `F_{pGl}^*` for `k ≤ 32`. -/
@[expose] def twoAdicRoot (k : Nat) : Nat := glPow OMEGA32 (2 ^ (32 - k))

/-- Elementary primality predicate (zero-Mathlib). -/
@[expose] def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

-- ============================================================================
-- Section 1: Exact Goldilocks Parameters & Golden Folding Identities
-- ============================================================================

theorem pGl_exact_formula : pGl = 2 ^ 64 - 2 ^ 32 + 1 := by decide

theorem eps_exact_formula : EPS = 2 ^ 32 - 1 := by decide

theorem pGl_pos : 0 < pGl := by decide

theorem two64_eq_pGl_add_eps : 2 ^ 64 = pGl + EPS := by decide

theorem two64_mod_pGl : 2 ^ 64 % pGl = EPS := by decide

theorem two96_mod_pGl : 2 ^ 96 % pGl = pGl - 1 := by decide

theorem two96_add_one_mod_pGl : (2 ^ 96 + 1) % pGl = 0 := by decide

theorem two192_mod_pGl : 2 ^ 192 % pGl = 1 := by decide

theorem pGl_sub_one_factorization : pGl - 1 = 2 ^ 32 * EPS := by decide

theorem pGl_sub_one_fermat_factors : pGl - 1 = 2 ^ 32 * 3 * 5 * 17 * 257 * 65537 := by decide

theorem inv2_mul_two_mod_pGl : (2 * INV2) % pGl = 1 := by decide

theorem bezout_seven_pGl_sub_one : 7 * dInv = 1 + 4 * (pGl - 1) := by decide

theorem seven_coprime_pGl_sub_one : Nat.gcd 7 (pGl - 1) = 1 := by decide

-- ============================================================================
-- Section 2: 128-Bit Fast-Fold Reduction Soundness (`∀ 0 ≤ x < 2^128`)
-- ============================================================================

theorem reduce128_step1_bounds (lo hi_hi : Nat) (hlo : lo < TWO64) (hhh : hi_hi < TWO32) :
    let s1 := if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi
    s1 < TWO64 ∧ (s1 + hi_hi) % pGl = lo % pGl := by
  dsimp only
  unfold pGl TWO64 TWO32 at *
  by_cases h : lo < hi_hi
  · simp only [h, ↓reduceIte]
    constructor
    · omega
    · have h1 : lo + 18446744069414584321 - hi_hi + hi_hi = lo + 18446744069414584321 := by omega
      rw [h1, Nat.add_mod_right]
  · simp only [h, ↓reduceIte]
    constructor
    · omega
    · have h1 : lo - hi_hi + hi_hi = lo := by omega
      rw [h1]

theorem reduce128_single_carry_no_second_overflow (s1 hi_lo : Nat)
    (hs1 : s1 < TWO64) (hhl : hi_lo < TWO32)
    (hcarry : s1 + hi_lo * EPS ≥ TWO64) :
    s1 + hi_lo * EPS - TWO64 + EPS < pGl := by
  unfold pGl EPS TWO64 TWO32 at *
  have hmul : hi_lo * 4294967295 ≤ 4294967295 * 4294967295 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem reduce128_lt_pGl (lo hi_lo hi_hi : Nat)
    (hlo : lo < TWO64) (hhl : hi_lo < TWO32) (hhh : hi_hi < TWO32) :
    reduce128 lo hi_lo hi_hi < pGl := by
  unfold reduce128
  dsimp only
  have hs1 : (if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi) < TWO64 :=
    (reduce128_step1_bounds lo hi_hi hlo hhh).1
  generalize hs1_def : (if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi) = s1 at hs1 ⊢
  by_cases hc : s1 + hi_lo * EPS ≥ TWO64
  · simp only [hc, ↓reduceIte]
    have hlt := reduce128_single_carry_no_second_overflow s1 hi_lo hs1 hhl hc
    have hnot : ¬(s1 + hi_lo * EPS - TWO64 + EPS ≥ pGl) := by omega
    simp only [hnot, ↓reduceIte]
    exact hlt
  · simp only [hc, ↓reduceIte]
    by_cases hp : s1 + hi_lo * EPS ≥ pGl
    · simp only [hp, ↓reduceIte]
      unfold pGl TWO64 at *
      omega
    · simp only [hp, ↓reduceIte]
      omega

theorem reduce128_eq_mod_pGl (lo hi_lo hi_hi : Nat)
    (hlo : lo < TWO64) (hhl : hi_lo < TWO32) (hhh : hi_hi < TWO32) :
    reduce128 lo hi_lo hi_hi = (lo + TWO64 * hi_lo + TWO96 * hi_hi) % pGl := by
  have hfold :
      (lo + TWO64 * hi_lo + TWO96 * hi_hi) % pGl =
      ((if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi) + hi_lo * EPS) % pGl := by
    have hlin :
        lo + TWO64 * hi_lo + TWO96 * hi_hi =
        (if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi) + hi_lo * EPS +
        pGl * (hi_lo + (TWO32 + 1) * hi_hi - (if lo < hi_hi then 1 else 0)) := by
      unfold pGl EPS TWO32 TWO64 TWO96 at *
      by_cases h : lo < hi_hi <;> simp only [h, ↓reduceIte] <;> omega
    rw [hlin, Nat.add_mul_mod_self_left]
  rw [hfold]
  unfold reduce128
  dsimp only
  have hs1 : (if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi) < TWO64 :=
    (reduce128_step1_bounds lo hi_hi hlo hhh).1
  generalize hs1_def : (if lo < hi_hi then lo + pGl - hi_hi else lo - hi_hi) = s1 at hs1 ⊢
  by_cases hc : s1 + hi_lo * EPS ≥ TWO64
  · simp only [hc, ↓reduceIte]
    have hlt : s1 + hi_lo * EPS - TWO64 + EPS < pGl :=
      reduce128_single_carry_no_second_overflow s1 hi_lo hs1 hhl hc
    have hnot : ¬(s1 + hi_lo * EPS - TWO64 + EPS ≥ pGl) := by omega
    simp only [hnot, ↓reduceIte]
    have hmod_eq : (s1 + hi_lo * EPS) % pGl = s1 + hi_lo * EPS - TWO64 + EPS := by
      have hsum_eq : s1 + hi_lo * EPS = (s1 + hi_lo * EPS - TWO64 + EPS) + pGl := by
        unfold pGl EPS TWO64 at *
        omega
      calc (s1 + hi_lo * EPS) % pGl
          = ((s1 + hi_lo * EPS - TWO64 + EPS) + pGl) % pGl := by rw [← hsum_eq]
        _ = (s1 + hi_lo * EPS - TWO64 + EPS) % pGl := Nat.add_mod_right _ _
        _ = s1 + hi_lo * EPS - TWO64 + EPS := Nat.mod_eq_of_lt hlt
    exact hmod_eq.symm
  · simp only [hc, ↓reduceIte]
    by_cases hp : s1 + hi_lo * EPS ≥ pGl
    · simp only [hp, ↓reduceIte]
      have hlt : s1 + hi_lo * EPS - pGl < pGl := by
        unfold pGl TWO64 at *
        omega
      have hmod_eq : (s1 + hi_lo * EPS) % pGl = s1 + hi_lo * EPS - pGl := by
        have hsum_eq : s1 + hi_lo * EPS = (s1 + hi_lo * EPS - pGl) + pGl := by omega
        calc (s1 + hi_lo * EPS) % pGl
            = ((s1 + hi_lo * EPS - pGl) + pGl) % pGl := by rw [← hsum_eq]
          _ = (s1 + hi_lo * EPS - pGl) % pGl := Nat.add_mod_right _ _
          _ = s1 + hi_lo * EPS - pGl := Nat.mod_eq_of_lt hlt
      exact hmod_eq.symm
    · simp only [hp, ↓reduceIte]
      exact (Nat.mod_eq_of_lt (by omega)).symm

theorem reduce128OfNat_exact (x : Nat) (hx : x < TWO128) :
    reduce128OfNat x = x % pGl := by
  unfold reduce128OfNat
  have hlo : x % TWO64 < TWO64 := Nat.mod_lt x (by decide)
  have hhl : (x / TWO64) % TWO32 < TWO32 := Nat.mod_lt _ (by decide)
  have hhh : x / TWO96 < TWO32 := by
    unfold TWO96 TWO32 TWO128 at *
    omega
  rw [reduce128_eq_mod_pGl _ _ _ hlo hhl hhh]
  have hdecomp : x % TWO64 + TWO64 * ((x / TWO64) % TWO32) + TWO96 * (x / TWO96) = x := by
    unfold TWO32 TWO64 TWO96 at *
    omega
  rw [hdecomp]

theorem reduce128Signed_eq_reduce128 (lo hi_lo hi_hi : Nat)
    (hlo : lo < TWO64) (hhl : hi_lo < TWO32) (hhh : hi_hi < TWO32) :
    reduce128Signed lo hi_lo hi_hi = reduce128 lo hi_lo hi_hi := by
  rw [reduce128_eq_mod_pGl lo hi_lo hi_hi hlo hhl hhh]
  unfold reduce128Signed
  have hdiff :
      ((lo + TWO64 * hi_lo + TWO96 * hi_hi : Nat) : Int) =
      ((lo : Int) + (hi_lo : Int) * (EPS : Int) - (hi_hi : Int)) +
      (pGl : Int) * ((hi_lo : Int) + ((TWO32 + 1 : Nat) : Int) * (hi_hi : Int)) := by
    unfold pGl EPS TWO32 TWO64 TWO96
    omega
  have hmod :
      ((lo : Int) + (hi_lo : Int) * (EPS : Int) - (hi_hi : Int)) % (pGl : Int) =
      (((lo + TWO64 * hi_lo + TWO96 * hi_hi) % pGl : Nat) : Int) := by
    have h1 : (((lo + TWO64 * hi_lo + TWO96 * hi_hi) % pGl : Nat) : Int) =
        ((lo + TWO64 * hi_lo + TWO96 * hi_hi : Nat) : Int) % (pGl : Int) :=
      Int.natCast_emod _ _
    rw [h1, hdiff, Int.add_mul_emod_self_left]
  rw [hmod]
  rfl

theorem reduce128_mul_exact (a b : Nat) (ha : a < pGl) (hb : b < pGl) :
    reduce128OfNat (a * b) = glMul a b := by
  have hlt : a * b < TWO128 := by
    have h1 : a < TWO64 := by unfold pGl TWO64 at *; omega
    have h2 : b < TWO64 := by unfold pGl TWO64 at *; omega
    have h3 : a * b < TWO64 * TWO64 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h4 : TWO64 * TWO64 = TWO128 := by decide
    omega
  exact reduce128OfNat_exact (a * b) hlt

-- ============================================================================
-- Section 3: Canonical Field Ring Laws (`glAdd`, `glSub`, `glNeg`, `glMul`, `glPow`)
-- ============================================================================

theorem glAdd_lt (a b : Nat) : glAdd a b < pGl := Nat.mod_lt _ pGl_pos

theorem glSub_lt (a b : Nat) : glSub a b < pGl := Nat.mod_lt _ pGl_pos

theorem glNeg_lt (a : Nat) : glNeg a < pGl := Nat.mod_lt _ pGl_pos

theorem glMul_lt (a b : Nat) : glMul a b < pGl := Nat.mod_lt _ pGl_pos

theorem glAdd_comm (a b : Nat) : glAdd a b = glAdd b a := by
  unfold glAdd; rw [Nat.add_comm]

theorem glAdd_assoc (a b c : Nat) : glAdd (glAdd a b) c = glAdd a (glAdd b c) := by
  unfold glAdd
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem glAdd_zero_left (a : Nat) : glAdd 0 a = glNorm a := by
  unfold glAdd glNorm; simp

theorem glAdd_zero_right (a : Nat) : glAdd a 0 = glNorm a := by
  unfold glAdd glNorm; simp

theorem glAdd_glNeg_right (a : Nat) : glAdd a (glNeg a) = 0 := by
  unfold glAdd glNeg
  have hlt : a % pGl < pGl := Nat.mod_lt a pGl_pos
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  have hsum : a % pGl + (pGl - a % pGl) = pGl := by omega
  rw [hsum, Nat.mod_self]

theorem glAdd_glNeg_left (a : Nat) : glAdd (glNeg a) a = 0 := by
  rw [glAdd_comm, glAdd_glNeg_right]

theorem glNeg_glNeg (a : Nat) : glNeg (glNeg a) = glNorm a := by
  unfold glNeg glNorm
  have hlt : a % pGl < pGl := Nat.mod_lt a pGl_pos
  by_cases h0 : a % pGl = 0
  · rw [h0]; decide
  · have h1 : pGl - a % pGl < pGl := by omega
    have hm1 : (pGl - a % pGl) % pGl = pGl - a % pGl := Nat.mod_eq_of_lt h1
    rw [hm1, hm1]
    have h2 : pGl - (pGl - a % pGl) = a % pGl := by omega
    rw [h2, Nat.mod_eq_of_lt hlt]

theorem glSub_eq_add_neg (a b : Nat) : glSub a b = glAdd a (glNeg b) := by
  unfold glSub glAdd glNeg
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

theorem glSub_self (a : Nat) : glSub a a = 0 := by
  rw [glSub_eq_add_neg, glAdd_glNeg_right]

theorem glAdd_sub_cancel (a b : Nat) : glSub (glAdd a b) b = glNorm a := by
  rw [glSub_eq_add_neg, glAdd_assoc, glAdd_glNeg_right, glAdd_zero_right]

theorem glMul_comm (a b : Nat) : glMul a b = glMul b a := by
  unfold glMul; rw [Nat.mul_comm]

theorem glMul_assoc (a b c : Nat) : glMul (glMul a b) c = glMul a (glMul b c) := by
  unfold glMul
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem glMul_zero_left (a : Nat) : glMul 0 a = 0 := by
  unfold glMul; simp

theorem glMul_zero_right (a : Nat) : glMul a 0 = 0 := by
  unfold glMul; simp

theorem glMul_one_left (a : Nat) : glMul 1 a = glNorm a := by
  unfold glMul glNorm; simp

theorem glMul_one_right (a : Nat) : glMul a 1 = glNorm a := by
  unfold glMul glNorm; simp

theorem glMul_add_left (a b c : Nat) :
    glMul a (glAdd b c) = glAdd (glMul a b) (glMul a c) := by
  unfold glMul glAdd
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem glMul_add_right (a b c : Nat) :
    glMul (glAdd a b) c = glAdd (glMul a c) (glMul b c) := by
  rw [glMul_comm, glMul_add_left, glMul_comm c a, glMul_comm c b]

theorem glMul_neg_right (a b : Nat) : glMul a (glNeg b) = glNeg (glMul a b) := by
  have hsum : glAdd (glMul a b) (glMul a (glNeg b)) = 0 := by
    rw [← glMul_add_left, glAdd_glNeg_right, glMul_zero_right]
  have h1 : glAdd (glNeg (glMul a b)) (glAdd (glMul a b) (glMul a (glNeg b))) =
      glNeg (glMul a b) := by
    rw [hsum, glAdd_zero_right]
    exact Nat.mod_eq_of_lt (glNeg_lt _)
  rw [← glAdd_assoc, glAdd_glNeg_left, glAdd_zero_left] at h1
  unfold glNorm at h1
  rw [Nat.mod_eq_of_lt (glMul_lt _ _)] at h1
  exact h1

theorem glMul_neg_left (a b : Nat) : glMul (glNeg a) b = glNeg (glMul a b) := by
  rw [glMul_comm, glMul_neg_right, glMul_comm]

theorem glMul_sub_left (a b c : Nat) :
    glMul a (glSub b c) = glSub (glMul a b) (glMul a c) := by
  rw [glSub_eq_add_neg, glMul_add_left, glMul_neg_right, ← glSub_eq_add_neg]

private theorem modPow4Step_eq_pow_mod (a d m : Nat) (hd : d < 4) :
    modPow4Step a d m = a ^ d % m := by
  match d with
  | 0 => rfl
  | 1 => simp [modPow4Step]
  | 2 => simp [modPow4Step, Nat.pow_two]
  | 3 =>
    simp only [modPow4Step]
    rw [Nat.mod_mul_mod]
    have hp3 : a ^ 3 = a * a * a := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hp3]
  | n + 4 => omega

theorem modPow16_eq_pow_mod (fuel a e m : Nat) (hf : e < 16 ^ fuel) :
    modPow16 fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    rfl
  | succ f ih =>
    simp only [modPow16]
    have hf2 : e / 16 < 16 ^ f := by
      have hp : 16 ^ (f + 1) = 16 * 16 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [ih (e / 16) hf2]
    rw [modPow4Step_eq_pow_mod a ((e / 4) % 4) m (Nat.mod_lt _ (by decide))]
    rw [modPow4Step_eq_pow_mod a (e % 4) m (Nat.mod_lt _ (by decide))]
    have hsq : ∀ k : Nat, (a ^ k % m * (a ^ k % m)) % m = a ^ (2 * k) % m := fun k => by
      rw [← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
    have hmul : ∀ u v : Nat, (a ^ u % m * (a ^ v % m)) % m = a ^ (u + v) % m := fun u v => by
      rw [← Nat.mul_mod, ← Nat.pow_add]
    rw [hsq (e / 16), hsq (2 * (e / 16)), hmul (2 * (2 * (e / 16))) ((e / 4) % 4)]
    rw [hsq (2 * (2 * (e / 16)) + (e / 4) % 4), hsq (2 * (2 * (2 * (e / 16)) + (e / 4) % 4))]
    rw [hmul _ (e % 4)]
    have hexp : 2 * (2 * (2 * (2 * (e / 16)) + e / 4 % 4)) + e % 4 = e := by omega
    rw [hexp]

private theorem evalSqChain_eq_pow_mod (m : Nat) :
    ∀ (chain : List Nat) (a e : Nat),
      validSqChain m (a % m) chain = true →
      e < 2 ^ chain.length →
      evalSqChain m e chain = a ^ e % m := by
  intro chain
  induction chain with
  | nil =>
    intro a e _ he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    rfl
  | cons s rest ih =>
    intro a e hval he
    simp only [validSqChain, Bool.and_eq_true, beq_iff_eq] at hval
    rcases hval with ⟨hs, hrest⟩
    have hsq : (s * s) % m = (a * a) % m := by rw [hs, ← Nat.mul_mod]
    rw [hsq] at hrest
    have he2 : e / 2 < 2 ^ rest.length := by
      simp only [List.length_cons] at he
      have hp : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have htail := ih (a * a) (e / 2) hrest he2
    have hpow2 : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
      rw [← Nat.pow_two, ← Nat.pow_mul]
    rw [hpow2] at htail
    simp only [evalSqChain]
    rw [htail, hs]
    by_cases hodd : e % 2 = 1
    · have hb : (e % 2 == 1) = true := by rw [hodd]; rfl
      simp only [hb, ↓reduceIte]
      rw [← Nat.mul_mod, ← Nat.pow_succ']
      have heq : (2 * (e / 2)).succ = e := by omega
      rw [heq]
    · have hb : (e % 2 == 1) = false := beq_false_of_ne hodd
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

theorem modPow_eq_pow_mod (a e m : Nat) (hm : 2 ≤ m) : modPow a e m = a ^ e % m := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [modPow]
    have hm_not : ¬(m ≤ 1) := by omega
    simp only [hm_not, ↓reduceIte]
    by_cases he : e = 0
    · subst he
      simp only [↓reduceIte, Nat.pow_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp only [he, ↓reduceIte]
      have hhalf_lt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      rw [ih (e / 2) hhalf_lt]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [hsq, Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_succ]
        have heq : (2 * (e / 2)).succ = e := by omega
        rw [heq]
      · simp only [hodd, ↓reduceIte]
        rw [hsq]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private theorem modPow_eq_modPow16 (fuel a e m : Nat) (hm : 2 ≤ m) (hf : e < 16 ^ fuel) :
    modPow a e m = modPow16 fuel a e m := by
  rw [modPow_eq_pow_mod a e m hm, modPow16_eq_pow_mod fuel a e m hf]

theorem glPow_eq_natPow_mod (a e : Nat) : glPow a e = a ^ e % pGl :=
  modPow_eq_pow_mod a e pGl (by decide)

theorem glPow_lt (a e : Nat) : glPow a e < pGl := by
  rw [glPow_eq_natPow_mod]
  exact Nat.mod_lt _ pGl_pos

theorem glPow_add (a e1 e2 : Nat) :
    glPow a (e1 + e2) = glMul (glPow a e1) (glPow a e2) := by
  rw [glPow_eq_natPow_mod, glPow_eq_natPow_mod, glPow_eq_natPow_mod]
  unfold glMul
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_add]

theorem glPow_mul (a e1 e2 : Nat) :
    glPow a (e1 * e2) = glPow (glPow a e1) e2 := by
  rw [glPow_eq_natPow_mod, glPow_eq_natPow_mod, glPow_eq_natPow_mod]
  rw [Nat.pow_mul]
  induction e2 with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_mod_mod]

theorem glMul_pow (a b e : Nat) :
    glPow (glMul a b) e = glMul (glPow a e) (glPow b e) := by
  rw [glPow_eq_natPow_mod, glPow_eq_natPow_mod, glPow_eq_natPow_mod]
  unfold glMul
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.mul_pow]
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_mod_mod]

-- ============================================================================
-- Section 4: 2-Adic FFT Root-of-Unity Structure
-- ============================================================================

theorem omega32_def_eq : OMEGA32 = glPow genGl EPS := by
  unfold glPow
  rw [modPow_eq_modPow16 9 genGl EPS pGl (by decide) (by decide)]
  decide

theorem omega32_order_2pow32 :
    glPow OMEGA32 (2 ^ 32) = 1 ∧ glPow OMEGA32 (2 ^ 31) = pGl - 1 := by
  unfold glPow
  rw [modPow_eq_modPow16 9 OMEGA32 (2 ^ 32) pGl (by decide) (by decide)]
  rw [modPow_eq_modPow16 9 OMEGA32 (2 ^ 31) pGl (by decide) (by decide)]
  decide

theorem twoAdicSubgroup_dvd_pGl_sub_one (k : Nat) (hk : k ≤ 32) :
    2 ^ k ∣ pGl - 1 := by
  refine ⟨2 ^ (32 - k) * EPS, ?_⟩
  rw [pGl_sub_one_factorization, ← Nat.mul_assoc, ← Nat.pow_add]
  have hadd : k + (32 - k) = 32 := by omega
  rw [hadd]

theorem twoAdicRoot_pow_eq_one (k : Nat) (hk : k ≤ 32) :
    glPow (twoAdicRoot k) (2 ^ k) = 1 := by
  unfold twoAdicRoot
  rw [← glPow_mul, ← Nat.pow_add]
  have hadd : 32 - k + k = 32 := by omega
  rw [hadd]
  exact omega32_order_2pow32.1

theorem twoAdicRoot_half_eq_neg_one (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 32) :
    glPow (twoAdicRoot k) (2 ^ (k - 1)) = pGl - 1 := by
  unfold twoAdicRoot
  rw [← glPow_mul, ← Nat.pow_add]
  have hadd : 32 - k + (k - 1) = 31 := by omega
  rw [hadd]
  exact omega32_order_2pow32.2

-- ============================================================================
-- Section 5: Zero-Mathlib Euler Totient, Lucas Primality (`IsPrime pGl`),
--            Fermat's Little Theorem & True Field Inverse `glInv`
-- ============================================================================

theorem dvd_of_gcd_one_mul {a b n : Nat} (hcop : Nat.gcd a n = 1) (hdvd : n ∣ a * b) :
    n ∣ b := by
  have h1 : n ∣ Nat.gcd (a * b) (n * b) := Nat.dvd_gcd hdvd ⟨b, rfl⟩
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

private theorem gcd_mul_one {a b n : Nat} (ha : Nat.gcd a n = 1) (hb : Nat.gcd b n = 1) :
    Nat.gcd (a * b) n = 1 := by
  have hgn : Nat.gcd (a * b) n ∣ n := Nat.gcd_dvd_right (a * b) n
  have hgab : Nat.gcd (a * b) n ∣ a * b := Nat.gcd_dvd_left (a * b) n
  have hga1 : Nat.gcd a (Nat.gcd (a * b) n) = 1 := by
    have hdv : Nat.gcd a (Nat.gcd (a * b) n) ∣ Nat.gcd a n :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a _) (Nat.dvd_trans (Nat.gcd_dvd_right a _) hgn)
    rw [ha] at hdv
    exact Nat.eq_one_of_dvd_one hdv
  have hgb : Nat.gcd (a * b) n ∣ b := dvd_of_gcd_one_mul hga1 hgab
  have hg1 : Nat.gcd (a * b) n ∣ Nat.gcd b n := Nat.dvd_gcd hgb hgn
  rw [hb] at hg1
  exact Nat.eq_one_of_dvd_one hg1

private theorem mul_cancel_mod {a x y n : Nat} (hcop : Nat.gcd a n = 1)
    (heq : (a * x) % n = (a * y) % n) : x % n = y % n := by
  have hstep : ∀ u v : Nat, u ≤ v → (a * u) % n = (a * v) % n → u % n = v % n := by
    intro u v hle hmod
    have hsub : (a * (v - u)) % n = 0 := by
      have h1 : a * v = a * u + a * (v - u) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hle]
      have h2 : (a * u + a * (v - u)) % n = a * u % n := by
        rw [← h1, hmod]
      have h3 : (a * u % n + a * (v - u) % n) % n = a * u % n := by
        rw [← Nat.add_mod, h2]
      by_cases hn : n = 0
      · subst hn; simp at hmod ⊢; omega
      · have hlt1 : a * u % n < n := Nat.mod_lt _ (by omega)
        have hlt2 : a * (v - u) % n < n := Nat.mod_lt _ (by omega)
        by_cases hsum : a * u % n + a * (v - u) % n < n
        · rw [Nat.mod_eq_of_lt hsum] at h3; omega
        · have hsublt : a * u % n + a * (v - u) % n - n < n := by omega
          have hrew : (a * u % n + a * (v - u) % n) % n = a * u % n + a * (v - u) % n - n := by
            have heq_add : a * u % n + a * (v - u) % n =
                (a * u % n + a * (v - u) % n - n) + n := by omega
            calc (a * u % n + a * (v - u) % n) % n
                = ((a * u % n + a * (v - u) % n - n) + n) % n := by rw [← heq_add]
              _ = (a * u % n + a * (v - u) % n - n) % n := Nat.add_mod_right _ _
              _ = a * u % n + a * (v - u) % n - n := Nat.mod_eq_of_lt hsublt
          rw [hrew] at h3
          omega
    have hdvd : n ∣ a * (v - u) := Nat.dvd_of_mod_eq_zero hsub
    have hdv2 : n ∣ (v - u) := dvd_of_gcd_one_mul hcop hdvd
    rcases hdv2 with ⟨k, hk⟩
    have hv : v = u + n * k := by omega
    rw [hv, Nat.add_mul_mod_self_left]
  by_cases hle : x ≤ y
  · exact hstep x y hle heq
  · exact (hstep y x (by omega) heq.symm).symm

/-- Product of a list of natural numbers. -/
private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | h :: t => if h = x then t else h :: eraseNat x t

private theorem mem_eraseNat_of_mem {x y : Nat} {l : List Nat} (hy : y ∈ eraseNat x l) :
    y ∈ l := by
  induction l with
  | nil => cases hy
  | cons h t ih =>
    unfold eraseNat at hy
    by_cases hxh : h = x
    · simp only [hxh, ↓reduceIte] at hy
      exact List.Mem.tail h hy
    · simp only [hxh, ↓reduceIte] at hy
      cases hy with
      | head => exact List.Mem.head t
      | tail _ hyt => exact List.Mem.tail h (ih hyt)

private theorem mem_eraseNat_of_ne {x y : Nat} {l : List Nat} (hne : y ≠ x) (hy : y ∈ l) :
    y ∈ eraseNat x l := by
  induction l with
  | nil => cases hy
  | cons h t ih =>
    unfold eraseNat
    by_cases hxh : h = x
    · simp only [hxh, ↓reduceIte]
      cases hy with
      | head => exact absurd hxh hne
      | tail _ hyt => exact hyt
    · simp only [hxh, ↓reduceIte]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hyt => exact List.Mem.tail h (ih hyt)

private theorem nodup_eraseNat (x : Nat) {l : List Nat} (hnd : l.Nodup) :
    (eraseNat x l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons h t ih =>
    have hnt := (List.nodup_cons.mp hnd).1
    have hdt := (List.nodup_cons.mp hnd).2
    unfold eraseNat
    by_cases hxh : h = x
    · simp only [hxh, ↓reduceIte]
      exact hdt
    · simp only [hxh, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => hnt (mem_eraseNat_of_mem hm), ih hdt⟩

private theorem length_eraseNat_of_mem {x : Nat} {l : List Nat} (hx : x ∈ l) :
    (eraseNat x l).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    unfold eraseNat
    by_cases hxh : h = x
    · simp only [hxh, ↓reduceIte, List.length_cons]
    · simp only [hxh, ↓reduceIte, List.length_cons]
      cases hx with
      | head => exact absurd rfl hxh
      | tail _ hxt => rw [← ih hxt]

private theorem listProd_erase {l : List Nat} {x : Nat} (hx : x ∈ l) :
    listProd l = x * listProd (eraseNat x l) := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    unfold eraseNat
    by_cases hxh : h = x
    · subst hxh
      simp only [↓reduceIte, listProd]
    · have hxt : x ∈ t := by
        cases hx with
        | head => exact absurd rfl hxh
        | tail _ hmem => exact hmem
      simp only [hxh, ↓reduceIte, listProd]
      rw [ih hxt, ← Nat.mul_assoc, Nat.mul_comm h x, Nat.mul_assoc]

private theorem listProd_eq_of_nodup_subset_len :
    ∀ (l1 l2 : List Nat),
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length = l2.length →
      listProd l1 = listProd l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ _ hlen
    cases l2 with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons h t ih =>
    intro l2 hnd1 hnd2 hsub hlen
    have hh2 : h ∈ l2 := hsub h (List.Mem.head t)
    have hnot : h ∉ t := (List.nodup_cons.mp hnd1).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd1).2
    have hnd2' : (eraseNat h l2).Nodup := nodup_eraseNat h hnd2
    have hsub' : ∀ x, x ∈ t → x ∈ eraseNat h l2 := by
      intro x hxt
      have hne : x ≠ h := fun hc => hnot (hc ▸ hxt)
      exact mem_eraseNat_of_ne hne (hsub x (List.Mem.tail h hxt))
    have hlen' : t.length = (eraseNat h l2).length := by
      have hle := length_eraseNat_of_mem hh2
      simp only [List.length_cons] at hlen
      omega
    have hrec := ih (eraseNat h l2) hndt hnd2' hsub' hlen'
    rw [listProd_erase hh2, listProd, hrec]

private theorem listProd_map_mul_mod (l : List Nat) (a n : Nat) :
    listProd (l.map (fun k => (a * k) % n)) % n = (a ^ l.length * listProd l) % n := by
  induction l with
  | nil => simp [listProd]
  | cons h t ih =>
    simp only [List.map, List.length_cons, listProd]
    rw [Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
    have hre : a * h * (a ^ t.length * listProd t) = a ^ (t.length + 1) * (h * listProd t) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hre]

private theorem gcd_listProd_one (l : List Nat) (n : Nat) (h : ∀ x, x ∈ l → Nat.gcd x n = 1) :
    Nat.gcd (listProd l) n = 1 := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [listProd]
    exact gcd_mul_one (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnt := (List.nodup_cons.mp h).1
    have hdt := (List.nodup_cons.mp h).2
    simp only [List.filter]
    cases p a
    · exact ih hdt
    · exact List.nodup_cons.mpr ⟨fun hmem => hnt (List.mem_filter.mp hmem).1, ih hdt⟩

private theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnt := (List.nodup_cons.mp h).1
    have hdt := (List.nodup_cons.mp h).2
    simp only [List.map]
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx y hy =>
      hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy)) hdt⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hyt, hfy⟩
    have hay : y = a := hinj y (List.Mem.tail a hyt) a (List.Mem.head t) hfy
    subst hay
    exact hnt hyt

private theorem nodup_append_singleton_cf {α : Type} {l : List α} {a : α}
    (hnd : l.Nodup) (hnot : a ∉ l) : (l ++ [a]).Nodup := by
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨(fun h => by cases h), List.nodup_nil⟩
  | cons h t ih =>
    have h1 := List.nodup_cons.mp hnd
    have hne : h ≠ a := fun heq => hnot (heq ▸ List.Mem.head t)
    have hnot_t : a ∉ t := fun hm => hnot (List.Mem.tail h hm)
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h1.2 hnot_t⟩
    rcases List.mem_append.mp hm with hmt | hma
    · exact h1.1 hmt
    · cases hma with
      | head => exact hne rfl
      | tail _ hn => cases hn

private theorem nodup_range_cf (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range_succ]
    refine nodup_append_singleton_cf ih (fun hm => ?_)
    have hlt := List.mem_range.mp hm
    omega

/-- List of integers in `[0, n)` coprime to `n`. -/
private def totientList (n : Nat) : List Nat :=
  (List.range n).filter (fun k => Nat.gcd k n == 1)

/-- Euler totient `phi(n)`. -/
private def totient (n : Nat) : Nat := (totientList n).length

private theorem gcd_mod_eq_gcd (x n : Nat) : Nat.gcd (x % n) n = Nat.gcd x n := by
  rw [Nat.gcd_comm x n, Nat.gcd_rec n x, Nat.gcd_comm]

private theorem euler_totient_theorem (n a : Nat) (hn : 2 ≤ n) (hcop : Nat.gcd a n = 1) :
    a ^ totient n % n = 1 := by
  let U := totientList n
  let V := U.map (fun k => (a * k) % n)
  have hU_nd : U.Nodup := nodup_filter _ (nodup_range_cf n)
  have hU_mem : ∀ x, x ∈ U → x < n ∧ Nat.gcd x n = 1 := by
    intro x hx
    have hf := List.mem_filter.mp hx
    exact ⟨List.mem_range.mp hf.1, eq_of_beq hf.2⟩
  have hV_sub : ∀ v, v ∈ V → v ∈ U := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨k, hk, rfl⟩
    have hk_p := hU_mem k hk
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    have hg : Nat.gcd ((a * k) % n) n = 1 := by
      rw [gcd_mod_eq_gcd]
      exact gcd_mul_one hcop hk_p.2
    rw [hg]; rfl
  have hV_nd : V.Nodup := by
    refine nodup_map_on ?_ hU_nd
    intro x hx y hy heq
    have hxm := mul_cancel_mod hcop heq
    rw [Nat.mod_eq_of_lt (hU_mem x hx).1, Nat.mod_eq_of_lt (hU_mem y hy).1] at hxm
    exact hxm
  have hlen : V.length = U.length := List.length_map _
  have hprod_eq : listProd V = listProd U :=
    listProd_eq_of_nodup_subset_len V U hV_nd hU_nd hV_sub hlen
  have hmod : (a ^ U.length * listProd U) % n = (1 * listProd U) % n := by
    rw [← listProd_map_mul_mod U a n, hprod_eq, Nat.one_mul]
  have hcopP : Nat.gcd (listProd U) n = 1 :=
    gcd_listProd_one U n (fun x hx => (hU_mem x hx).2)
  rw [Nat.mul_comm (a ^ U.length), Nat.mul_comm 1] at hmod
  have hfin := mul_cancel_mod hcopP hmod
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hfin
  exact hfin

private theorem pow_gcd_mod_one {a n : Nat} (hn : 2 ≤ n) (x y : Nat)
    (hx : a ^ x % n = 1) (hy : a ^ y % n = 1) :
    a ^ Nat.gcd x y % n = 1 := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases hy0 : y = 0
    · subst hy0; simp [hx]
    · have hmod_lt : x % y < y := Nat.mod_lt x (by omega)
      have hrem : a ^ (x % y) % n = 1 := by
        have hdecomp : x = y * (x / y) + x % y := (Nat.div_add_mod x y).symm
        have hpow_mul_one : ∀ k : Nat, (a ^ y) ^ k % n = 1 := by
          intro k
          induction k with
          | zero => rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by omega)
          | succ k ihk =>
            rw [Nat.pow_succ, Nat.mul_mod, ihk, hy, Nat.one_mul]
            exact Nat.mod_eq_of_lt (by omega)
        have h1 : a ^ x % n = a ^ (x % y) % n := by
          have hpx : a ^ x = (a ^ y) ^ (x / y) * a ^ (x % y) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, ← hdecomp]
          rw [hpx, Nat.mul_mod, hpow_mul_one (x / y), Nat.one_mul, Nat.mod_mod]
        rw [← h1, hx]
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (x % y) hmod_lt y hy hrem

private def findProperDivAux (m : Nat) : Nat → Option Nat
  | 0 => none
  | 1 => none
  | k + 2 => if m % (k + 2) = 0 then some (k + 2) else findProperDivAux m (k + 1)

private theorem findProperDivAux_some (m k d : Nat)
    (h : findProperDivAux m k = some d) : 2 ≤ d ∧ d ≤ k ∧ d ∣ m := by
  induction k with
  | zero => simp [findProperDivAux] at h
  | succ k ih =>
    cases k with
    | zero => simp [findProperDivAux] at h
    | succ k =>
      unfold findProperDivAux at h
      by_cases hmod : m % (k + 2) = 0
      · simp only [hmod, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨by omega, Nat.le_refl _, Nat.dvd_of_mod_eq_zero hmod⟩
      · simp only [hmod, ↓reduceIte] at h
        rcases ih h with ⟨h2, hle, hdvd⟩
        exact ⟨h2, by omega, hdvd⟩

private theorem findProperDivAux_none (m k : Nat)
    (h : findProperDivAux m k = none) :
    ∀ d : Nat, 2 ≤ d → d ≤ k → ¬ (d ∣ m) := by
  induction k with
  | zero => intro d _ hle; omega
  | succ k ih =>
    cases k with
    | zero => intro d _ hle; omega
    | succ k =>
      unfold findProperDivAux at h
      by_cases hmod : m % (k + 2) = 0
      · simp only [hmod, ↓reduceIte] at h
        cases h
      · simp only [hmod, ↓reduceIte] at h
        intro d hd2 hle hdvd
        by_cases hdk : d = k + 2
        · subst hdk
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih h d hd2 (by omega) hdvd

theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) :
    ∃ q : Nat, IsPrime q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases hdiv : findProperDivAux m (m - 1) with
    | none =>
      refine ⟨m, ⟨hm, fun d hd => ?_⟩, Nat.dvd_refl m⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdm : d = m
        · exact Or.inr hdm
        · exfalso
          have hd_pos : 0 < d := by
            cases d with
            | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega
            | succ _ => exact Nat.succ_pos _
          have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
          exact findProperDivAux_none m (m - 1) hdiv d (by omega) (by omega) hd
    | some d =>
      have hspec := findProperDivAux_some m (m - 1) d hdiv
      have hd_lt : d < m := by omega
      rcases ih d hd_lt hspec.1 with ⟨q, hqp, hqd⟩
      exact ⟨q, hqp, Nat.dvd_trans hqd hspec.2.2⟩

private theorem filter_length_add_two_le (p : Nat → Bool) {l : List Nat} {x y : Nat}
    (hnd : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y)
    (hpx : p x = false) (hpy : p y = false) :
    (l.filter p).length + 2 ≤ l.length := by
  induction l generalizing x y with
  | nil => cases hx
  | cons h t ih =>
    have hndt := (List.nodup_cons.mp hnd).2
    have hflt_le : ∀ (xs : List Nat), (xs.filter p).length ≤ xs.length :=
      fun xs => List.length_filter_le p xs
    have hflt_one : ∀ (xs : List Nat) (z : Nat), z ∈ xs → p z = false →
        (xs.filter p).length + 1 ≤ xs.length := by
      intro xs z hz hpz
      induction xs with
      | nil => cases hz
      | cons a b ihb =>
        simp only [List.filter, List.length_cons]
        cases hz with
        | head =>
          rw [hpz]
          dsimp only
          have := hflt_le b; omega
        | tail _ hzb =>
          have := ihb hzb
          cases p a <;> simp <;> omega
    simp only [List.filter, List.length_cons]
    cases hx with
    | head =>
      have hyt : y ∈ t := by
        cases hy with
        | head => exact absurd rfl hne
        | tail _ hmem => exact hmem
      rw [hpx]
      dsimp only
      have := hflt_one t y hyt hpy
      omega
    | tail _ hxt =>
      cases hy with
      | head =>
        rw [hpy]
        dsimp only
        have := hflt_one t x hxt hpx
        omega
      | tail _ hyt =>
        have := ih hndt hxt hyt hne hpx hpy
        cases p h <;> simp <;> omega

private theorem lucas_primality (n a : Nat) (hn : 2 ≤ n)
    (hfull : a ^ (n - 1) % n = 1)
    (hcrit : ∀ q : Nat, IsPrime q → q ∣ (n - 1) → a ^ ((n - 1) / q) % n ≠ 1) :
    IsPrime n := by
  have hcop : Nat.gcd a n = 1 := by
    let g := Nat.gcd a n
    have hga : g ∣ a := Nat.gcd_dvd_left a n
    have hgn : g ∣ n := Nat.gcd_dvd_right a n
    have hgpow : g ∣ a ^ (n - 1) := by
      have hne : n - 1 ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨k, hk⟩
      rw [hk, Nat.pow_succ]
      exact Nat.dvd_trans hga ⟨a ^ k, Nat.mul_comm _ _⟩
    have h1 : a ^ (n - 1) = n * (a ^ (n - 1) / n) + 1 := by
      have := (Nat.div_add_mod (a ^ (n - 1)) n).symm
      rw [hfull] at this
      exact this
    have hg_mul : g ∣ n * (a ^ (n - 1) / n) := Nat.dvd_trans hgn ⟨_, rfl⟩
    have hg1 : g ∣ 1 := by
      have hsub : 1 = a ^ (n - 1) - n * (a ^ (n - 1) / n) := by omega
      rw [hsub]
      exact Nat.dvd_sub hgpow hg_mul
    exact Nat.eq_one_of_dvd_one hg1
  refine ⟨hn, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdn : d = n
    · exact Or.inr hdn
    · exfalso
      have hd_pos : 0 < d := by
        cases d with
        | zero =>
          rcases hd with ⟨k, hk⟩
          simp at hk
          omega
        | succ _ => exact Nat.succ_pos _
      have hd_lt : d < n := by
        have := Nat.le_of_dvd (by omega) hd
        omega
      have htot_lt : totient n < n - 1 := by
        unfold totient totientList
        have h0 : 0 ∈ List.range n := List.mem_range.mpr (by omega)
        have hdm : d ∈ List.range n := List.mem_range.mpr hd_lt
        have hp0 : (Nat.gcd 0 n == 1) = false := by
          rw [Nat.gcd_zero_left]
          exact beq_false_of_ne (by omega)
        have hpd : (Nat.gcd d n == 1) = false := by
          have hgd : Nat.gcd d n = d := Nat.gcd_eq_left hd
          rw [hgd]
          exact beq_false_of_ne hd1
        have hle := filter_length_add_two_le (fun k => Nat.gcd k n == 1)
          (nodup_range_cf n) h0 hdm (by omega) hp0 hpd
        rw [List.length_range] at hle
        omega
      have htot_pos : 0 < totient n := by
        unfold totient totientList
        have h1m : 1 ∈ (List.range n).filter (fun k => Nat.gcd k n == 1) := by
          refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
          simp
        exact List.length_pos_of_mem h1m
      have heul : a ^ totient n % n = 1 := euler_totient_theorem n a hn hcop
      let g := Nat.gcd (totient n) (n - 1)
      have hgp : a ^ g % n = 1 := pow_gcd_mod_one hn (totient n) (n - 1) heul hfull
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ htot_pos
      have hg_le : g ≤ totient n := Nat.le_of_dvd htot_pos (Nat.gcd_dvd_left _ _)
      have hg_dvd : g ∣ (n - 1) := Nat.gcd_dvd_right _ _
      let m := (n - 1) / g
      have hgm : g * m = n - 1 := Nat.mul_div_cancel' hg_dvd
      have hm2 : 2 ≤ m := by
        by_cases hmlt : 2 ≤ m
        · exact hmlt
        · exfalso
          have hm_le : m ≤ 1 := by omega
          have hle_g : n - 1 ≤ g := by
            rw [← hgm]
            calc g * m ≤ g * 1 := Nat.mul_le_mul_left g hm_le
              _ = g := Nat.mul_one g
          omega
      rcases exists_prime_dvd m hm2 with ⟨q, hqp, hqm⟩
      rcases hqm with ⟨r, hr⟩
      have hq_dvd : q ∣ (n - 1) := ⟨g * r, by rw [← hgm, hr]; ac_rfl⟩
      have hdiv_q : (n - 1) / q = g * r := by
        have hq_pos : 0 < q := by have := hqp.1; omega
        have hmul : q * (g * r) = n - 1 := by rw [← hgm, hr]; ac_rfl
        rw [← hmul, Nat.mul_div_cancel_left _ hq_pos]
      have hbad : a ^ ((n - 1) / q) % n = 1 := by
        rw [hdiv_q, Nat.pow_mul]
        have hpow_one : ∀ k : Nat, (a ^ g) ^ k % n = 1 := by
          intro k
          induction k with
          | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
          | succ k ihk =>
            rw [Nat.pow_succ, Nat.mul_mod, ihk, hgp, Nat.one_mul,
              Nat.mod_eq_of_lt (by omega : 1 < n)]
        exact hpow_one r
      exact hcrit q hqp hq_dvd hbad

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg_dvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hg_dvd with h1 | hp'
  · exact Or.inr (dvd_of_gcd_one_mul h1 hd)
  · left
    rw [← hp']
    exact Nat.gcd_dvd_left a p

private theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (hd : p ∣ a ^ k) :
    p ∣ a := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at hd
    have h1 := Nat.eq_one_of_dvd_one hd
    have := hp.1
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih h1
    · exact h2

private theorem prime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := by
    cases d with
    | zero => rcases hd with ⟨k, hk⟩; simp at hk
    | succ _ => exact Nat.succ_pos _
  omega

private theorem lucas_fermat_prime (fuel p a k : Nat) (hp2 : 2 ≤ p)
    (hfuel : p - 1 < 16 ^ fuel)
    (heq : p - 1 = 2 ^ k)
    (hfull : modPow16 fuel a (p - 1) p = 1)
    (hhalf : modPow16 fuel a ((p - 1) / 2) p ≠ 1) :
    IsPrime p := by
  refine lucas_primality p a hp2 ?_ ?_
  · rw [← modPow16_eq_pow_mod fuel a (p - 1) p hfuel]; exact hfull
  · intro q hqp hqd
    rw [heq] at hqd
    have hq2 : q ∣ 2 := prime_dvd_pow hqp hqd
    rcases prime_two.2 q hq2 with h1 | h2
    · have := hqp.1; omega
    · subst h2
      have hfuel2 : (p - 1) / 2 < 16 ^ fuel := by omega
      rw [← modPow16_eq_pow_mod fuel a ((p - 1) / 2) p hfuel2]
      exact hhalf

private theorem prime_3 : IsPrime 3 :=
  lucas_fermat_prime 1 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_5 : IsPrime 5 :=
  lucas_fermat_prime 1 5 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_17 : IsPrime 17 :=
  lucas_fermat_prime 2 17 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_257 : IsPrime 257 :=
  lucas_fermat_prime 3 257 3 8 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_65537 : IsPrime 65537 :=
  lucas_fermat_prime 5 65537 3 16 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pow7SqChain_valid : validSqChain pGl (7 % pGl) pow7SqChain = true := by decide
private theorem pow7SqChain_len : pow7SqChain.length = 64 := by decide

private theorem pow7_eval_eq (e : Nat) (he : e < TWO64) :
    evalSqChain pGl e pow7SqChain = 7 ^ e % pGl := by
  refine evalSqChain_eq_pow_mod pGl pow7SqChain 7 e pow7SqChain_valid ?_
  rw [pow7SqChain_len]
  exact he

private theorem pGl_lucas_witness_full : evalSqChain pGl (pGl - 1) pow7SqChain = 1 := by decide
private theorem pGl_lucas_witness_2 : evalSqChain pGl ((pGl - 1) / 2) pow7SqChain ≠ 1 := by decide
private theorem pGl_lucas_witness_3 : evalSqChain pGl ((pGl - 1) / 3) pow7SqChain ≠ 1 := by decide
private theorem pGl_lucas_witness_5 : evalSqChain pGl ((pGl - 1) / 5) pow7SqChain ≠ 1 := by decide
private theorem pGl_lucas_witness_17 :
    evalSqChain pGl ((pGl - 1) / 17) pow7SqChain ≠ 1 := by decide
private theorem pGl_lucas_witness_257 :
    evalSqChain pGl ((pGl - 1) / 257) pow7SqChain ≠ 1 := by decide
private theorem pGl_lucas_witness_65537 :
    evalSqChain pGl ((pGl - 1) / 65537) pow7SqChain ≠ 1 := by decide

/-- Complete zero-Mathlib proof that the 64-bit Goldilocks modulus `pGl = 2^64 - 2^32 + 1`
    is PRIME, via the Fermat-prime tower Pratt/Lucas primality certificate. -/
theorem pGl_isPrime : IsPrime pGl := by
  have hp2 : 2 ≤ pGl := by decide
  have hlt64 : pGl - 1 < TWO64 := by decide
  refine lucas_primality pGl 7 hp2 ?_ ?_
  · rw [← pow7_eval_eq (pGl - 1) hlt64]
    exact pGl_lucas_witness_full
  · intro q hqp hqd
    rw [pGl_sub_one_fermat_factors] at hqd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 := by
      have hq1 : q ≠ 1 := by have := hqp.1; omega
      rcases prime_dvd_mul hqp hqd with hleft | h65537
      · rcases prime_dvd_mul hqp hleft with hleft2 | h257
        · rcases prime_dvd_mul hqp hleft2 with hleft3 | h17
          · rcases prime_dvd_mul hqp hleft3 with hleft4 | h5
            · rcases prime_dvd_mul hqp hleft4 with h2pow | h3
              · have h2d := prime_dvd_pow hqp h2pow
                rcases prime_two.2 q h2d with hc | rfl
                · exact absurd hc hq1
                · exact Or.inl rfl
              · rcases prime_3.2 q h3 with hc | rfl
                · exact absurd hc hq1
                · exact Or.inr (Or.inl rfl)
            · rcases prime_5.2 q h5 with hc | rfl
              · exact absurd hc hq1
              · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases prime_17.2 q h17 with hc | rfl
            · exact absurd hc hq1
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases prime_257.2 q h257 with hc | rfl
          · exact absurd hc hq1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases prime_65537.2 q h65537 with hc | rfl
        · exact absurd hc hq1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hltq : (pGl - 1) / q < TWO64 := by
      have : (pGl - 1) / q ≤ pGl - 1 := Nat.div_le_self _ _
      omega
    rw [← pow7_eval_eq ((pGl - 1) / q) hltq]
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pGl_lucas_witness_2
    · exact pGl_lucas_witness_3
    · exact pGl_lucas_witness_5
    · exact pGl_lucas_witness_17
    · exact pGl_lucas_witness_257
    · exact pGl_lucas_witness_65537

private theorem range_succ_eq_zero_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    calc List.range (m + 1 + 1)
        = List.range (m + 1) ++ [m + 1] := List.range_succ
      _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
      _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
      _ = 0 :: (List.range m ++ [m]).map (· + 1) := by rw [List.map_append, List.map_singleton]
      _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]

private theorem totient_of_prime {p : Nat} (hp : IsPrime p) : totient p = p - 1 := by
  unfold totient totientList
  have hpe : p = (p - 1) + 1 := by have := hp.1; omega
  have hrange : List.range p = 0 :: (List.range (p - 1)).map (· + 1) := by
    rw [← range_succ_eq_zero_cons, ← hpe]
  rw [hrange]
  simp only [List.filter]
  have hp0 : (Nat.gcd 0 p == 1) = false := by
    rw [Nat.gcd_zero_left]
    exact beq_false_of_ne (by have := hp.1; omega)
  rw [hp0]
  have hall : ∀ k ∈ (List.range (p - 1)).map (· + 1), (Nat.gcd k p == 1) = true := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨m, hm, rfl⟩
    have hlt : m + 1 < p := by have := List.mem_range.mp hm; have := hp.1; omega
    have hgd : Nat.gcd (m + 1) p ∣ p := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd (m + 1) p ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) (Nat.gcd_dvd_left _ _)
    rcases hp.2 _ hgd with h1 | hp'
    · rw [h1]; rfl
    · omega
  have hfeq : ((List.range (p - 1)).map (· + 1)).filter (fun k => Nat.gcd k p == 1) =
      (List.range (p - 1)).map (· + 1) :=
    List.filter_eq_self.mpr hall
  rw [hfeq, List.length_map, List.length_range]

/-- Unconditional Fermat's Little Theorem over `F_{pGl}`. -/
theorem gl_fermat_little (a : Nat) (ha : a % pGl ≠ 0) :
    glPow a (pGl - 1) = 1 := by
  have hcop : Nat.gcd a pGl = 1 := by
    rcases pGl_isPrime.2 (Nat.gcd a pGl) (Nat.gcd_dvd_right a pGl) with h1 | hp
    · exact h1
    · exfalso
      have hd : pGl ∣ a := by rw [← hp]; exact Nat.gcd_dvd_left a pGl
      exact ha (Nat.mod_eq_zero_of_dvd hd)
  rw [glPow_eq_natPow_mod, ← totient_of_prime pGl_isPrime]
  exact euler_totient_theorem pGl a pGl_isPrime.1 hcop

/-- True multiplicative inverse right law over `F_{pGl}`. -/
theorem glMul_glInv_right (a : Nat) (ha : a % pGl ≠ 0) :
    glMul a (glInv a) = 1 := by
  unfold glInv
  have h1 : glMul a (glPow a (pGl - 2)) = glPow a (1 + (pGl - 2)) := by
    rw [glPow_add]
    have hp1 : glPow a 1 = glNorm a := by
      rw [glPow_eq_natPow_mod, Nat.pow_one]; rfl
    rw [hp1]
    unfold glMul glNorm
    rw [Nat.mod_mul_mod]
  rw [h1]
  have he : 1 + (pGl - 2) = pGl - 1 := by decide
  rw [he]
  exact gl_fermat_little a ha

/-- True multiplicative inverse left law over `F_{pGl}`. -/
theorem glMul_glInv_left (a : Nat) (ha : a % pGl ≠ 0) :
    glMul (glInv a) a = 1 := by
  rw [glMul_comm]
  exact glMul_glInv_right a ha

/-- Integral domain law: `glMul a b = 0 ↔ a % pGl = 0 ∨ b % pGl = 0`. -/
theorem glMul_eq_zero_iff (a b : Nat) :
    glMul a b = 0 ↔ a % pGl = 0 ∨ b % pGl = 0 := by
  constructor
  · intro h
    have hd : pGl ∣ a * b := Nat.dvd_of_mod_eq_zero h
    rcases prime_dvd_mul pGl_isPrime hd with ha | hb
    · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)
  · intro h
    unfold glMul
    rcases h with ha | hb
    · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

/-- Nonzero left cancellation law in `F_{pGl}`. -/
theorem glMul_cancel_left (a b c : Nat) (ha : a % pGl ≠ 0)
    (heq : glMul a b = glMul a c) :
    glNorm b = glNorm c := by
  have h1 : glMul (glInv a) (glMul a b) = glMul (glInv a) (glMul a c) := by rw [heq]
  rw [← glMul_assoc, ← glMul_assoc, glMul_glInv_left a ha, glMul_one_left, glMul_one_left] at h1
  exact h1

-- ============================================================================
-- Section 6: Canonical Field Element Subtype `GlElem` (`v < pGl`)
-- ============================================================================

/-- Canonical element of the Goldilocks prime field `F_{pGl}` (`val < pGl` enforced by type). -/
structure GlElem where
  /-- Canonical representative in `[0, pGl)`. -/
  val : Nat
  /-- Proof that the representative is strictly below `pGl`. -/
  isLt : val < pGl
  deriving Repr

@[ext] theorem GlElem.ext {a b : GlElem} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq GlElem := fun a b =>
  if h : a.val = b.val then isTrue (GlElem.ext h)
  else isFalse (fun heq => h (congrArg GlElem.val heq))

namespace GlElem

/-- Canonical injection from `Nat` into `GlElem` via modulo `pGl`. -/
@[expose] def ofNat (x : Nat) : GlElem :=
  ⟨x % pGl, Nat.mod_lt x pGl_pos⟩

/-- Additive identity `0 ∈ F_{pGl}`. -/
@[expose] def zero : GlElem := ⟨0, pGl_pos⟩

/-- Multiplicative identity `1 ∈ F_{pGl}`. -/
@[expose] def one : GlElem := ⟨1, by decide⟩

/-- Element `2 ∈ F_{pGl}`. -/
@[expose] def two : GlElem := ⟨2, by decide⟩

/-- Multiplicative inverse of `2` in `F_{pGl}`. -/
@[expose] def inv2 : GlElem := ⟨INV2, by decide⟩

/-- Quadratic non-residue `7 ∈ F_{pGl}`. -/
@[expose] def seven : GlElem := ⟨7, by decide⟩

/-- Primitive `2^32`-th root of unity in `F_{pGl}`. -/
@[expose] def omega32 : GlElem := ⟨OMEGA32, by decide⟩

/-- Canonical `pGl - 1` (`-1 ∈ F_{pGl}`). -/
@[expose] def negOne : GlElem := ⟨pGl - 1, by decide⟩

instance : Inhabited GlElem := ⟨zero⟩

/-- Field addition over `GlElem`. -/
@[expose] def add (a b : GlElem) : GlElem := ⟨glAdd a.val b.val, glAdd_lt _ _⟩

/-- Field additive negation over `GlElem`. -/
@[expose] def neg (a : GlElem) : GlElem := ⟨glNeg a.val, glNeg_lt _⟩

/-- Field subtraction over `GlElem`. -/
@[expose] def sub (a b : GlElem) : GlElem := ⟨glSub a.val b.val, glSub_lt _ _⟩

/-- Field multiplication over `GlElem`. -/
@[expose] def mul (a b : GlElem) : GlElem := ⟨glMul a.val b.val, glMul_lt _ _⟩

/-- Field exponentiation over `GlElem`. -/
@[expose] def pow (a : GlElem) (e : Nat) : GlElem := ⟨glPow a.val e, glPow_lt _ _⟩

/-- Field multiplicative inverse over `GlElem` (`0⁻¹ = 0`). -/
@[expose] def inv (a : GlElem) : GlElem := ⟨glInv a.val, glPow_lt _ _⟩

/-- Primitive `2^k`-th root of unity in `GlElem` for `k ≤ 32`. -/
@[expose] def twoAdicRoot (k : Nat) : GlElem :=
  ⟨Papers.zk_goldilocks_poseidon2_fri.twoAdicRoot k, glPow_lt _ _⟩

/-- Single-carry 128-bit fast-fold reduction into `GlElem` for `x < 2^128`. -/
@[expose] def reduce128 (x : Nat) (hx : x < TWO128) : GlElem :=
  ⟨reduce128OfNat x,
   reduce128_lt_pGl (x % TWO64) ((x / TWO64) % TWO32) (x / TWO96)
     (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
     (by unfold TWO96 TWO32 TWO128 at *; omega)⟩

theorem add_comm (a b : GlElem) : add a b = add b a :=
  GlElem.ext (glAdd_comm a.val b.val)

theorem add_assoc (a b c : GlElem) : add (add a b) c = add a (add b c) :=
  GlElem.ext (glAdd_assoc a.val b.val c.val)

theorem add_zero_left (a : GlElem) : add zero a = a := by
  apply GlElem.ext
  change glAdd 0 a.val = a.val
  rw [glAdd_zero_left, glNorm, Nat.mod_eq_of_lt a.isLt]

theorem add_zero_right (a : GlElem) : add a zero = a := by
  rw [add_comm, add_zero_left]

theorem add_neg_right (a : GlElem) : add a (neg a) = zero :=
  GlElem.ext (glAdd_glNeg_right a.val)

theorem add_neg_left (a : GlElem) : add (neg a) a = zero :=
  GlElem.ext (glAdd_glNeg_left a.val)

theorem neg_neg (a : GlElem) : neg (neg a) = a := by
  apply GlElem.ext
  change glNeg (glNeg a.val) = a.val
  rw [glNeg_glNeg, glNorm, Nat.mod_eq_of_lt a.isLt]

theorem sub_eq_add_neg (a b : GlElem) : sub a b = add a (neg b) :=
  GlElem.ext (glSub_eq_add_neg a.val b.val)

theorem sub_self (a : GlElem) : sub a a = zero :=
  GlElem.ext (glSub_self a.val)

theorem add_sub_cancel (a b : GlElem) : sub (add a b) b = a := by
  apply GlElem.ext
  change glSub (glAdd a.val b.val) b.val = a.val
  rw [glAdd_sub_cancel, glNorm, Nat.mod_eq_of_lt a.isLt]

theorem sub_eq_zero_iff (a b : GlElem) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 : add (sub a b) b = add zero b := by rw [h]
    rw [sub_eq_add_neg, add_assoc, add_neg_left, add_zero_right, add_zero_left] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem mul_comm (a b : GlElem) : mul a b = mul b a :=
  GlElem.ext (glMul_comm a.val b.val)

theorem mul_assoc (a b c : GlElem) : mul (mul a b) c = mul a (mul b c) :=
  GlElem.ext (glMul_assoc a.val b.val c.val)

theorem mul_zero_left (a : GlElem) : mul zero a = zero :=
  GlElem.ext (glMul_zero_left a.val)

theorem mul_zero_right (a : GlElem) : mul a zero = zero :=
  GlElem.ext (glMul_zero_right a.val)

theorem mul_one_left (a : GlElem) : mul one a = a := by
  apply GlElem.ext
  change glMul 1 a.val = a.val
  rw [glMul_one_left, glNorm, Nat.mod_eq_of_lt a.isLt]

theorem mul_one_right (a : GlElem) : mul a one = a := by
  rw [mul_comm, mul_one_left]

theorem mul_add_left (a b c : GlElem) : mul a (add b c) = add (mul a b) (mul a c) :=
  GlElem.ext (glMul_add_left a.val b.val c.val)

theorem mul_add_right (a b c : GlElem) : mul (add a b) c = add (mul a c) (mul b c) :=
  GlElem.ext (glMul_add_right a.val b.val c.val)

theorem mul_neg_right (a b : GlElem) : mul a (neg b) = neg (mul a b) :=
  GlElem.ext (glMul_neg_right a.val b.val)

theorem mul_neg_left (a b : GlElem) : mul (neg a) b = neg (mul a b) :=
  GlElem.ext (glMul_neg_left a.val b.val)

theorem mul_sub_left (a b c : GlElem) : mul a (sub b c) = sub (mul a b) (mul a c) :=
  GlElem.ext (glMul_sub_left a.val b.val c.val)

theorem mul_sub_right (a b c : GlElem) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub_left, mul_comm c a, mul_comm c b]

theorem val_mod_ne_zero {a : GlElem} (ha : a ≠ zero) : a.val % pGl ≠ 0 := by
  rw [Nat.mod_eq_of_lt a.isLt]
  intro hv
  exact ha (GlElem.ext hv)

theorem fermat_little (a : GlElem) (ha : a ≠ zero) : pow a (pGl - 1) = one :=
  GlElem.ext (gl_fermat_little a.val (val_mod_ne_zero ha))

theorem mul_inv_right (a : GlElem) (ha : a ≠ zero) : mul a (inv a) = one :=
  GlElem.ext (glMul_glInv_right a.val (val_mod_ne_zero ha))

theorem mul_inv_left (a : GlElem) (ha : a ≠ zero) : mul (inv a) a = one :=
  GlElem.ext (glMul_glInv_left a.val (val_mod_ne_zero ha))

theorem mul_eq_zero_iff (a b : GlElem) : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    have hv : glMul a.val b.val = 0 := congrArg GlElem.val h
    rcases (glMul_eq_zero_iff a.val b.val).mp hv with ha | hb
    · rw [Nat.mod_eq_of_lt a.isLt] at ha
      exact Or.inl (GlElem.ext ha)
    · rw [Nat.mod_eq_of_lt b.isLt] at hb
      exact Or.inr (GlElem.ext hb)
  · intro h
    rcases h with rfl | rfl
    · exact mul_zero_left _
    · exact mul_zero_right _

theorem mul_cancel_left (a b c : GlElem) (ha : a ≠ zero) (heq : mul a b = mul a c) : b = c := by
  have h1 := glMul_cancel_left a.val b.val c.val (val_mod_ne_zero ha) (congrArg GlElem.val heq)
  unfold glNorm at h1
  rw [Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt c.isLt] at h1
  exact GlElem.ext h1

theorem mul_inv2_two (a : GlElem) : mul inv2 (mul two a) = a := by
  rw [← mul_assoc]
  have h2 : mul inv2 two = one := GlElem.ext (by
    change (INV2 * 2) % pGl = 1
    rw [Nat.mul_comm]
    exact inv2_mul_two_mod_pGl)
  rw [h2, mul_one_left]

theorem reduce128_exact (x : Nat) (hx : x < TWO128) : reduce128 x hx = ofNat x :=
  GlElem.ext (reduce128OfNat_exact x hx)

theorem reduce128_mul_exact (a b : GlElem) :
    reduce128 (a.val * b.val) (by
      have ha : a.val < TWO64 := by
        have := a.isLt; unfold pGl TWO64 at *; omega
      have hb : b.val < TWO64 := by
        have := b.isLt; unfold pGl TWO64 at *; omega
      have h1 : a.val * b.val < TWO64 * TWO64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      have h2 : TWO64 * TWO64 = TWO128 := by decide
      omega) = mul a b :=
  GlElem.ext (Papers.zk_goldilocks_poseidon2_fri.reduce128_mul_exact a.val b.val a.isLt b.isLt)

theorem twoAdicRoot_pow_eq_one (k : Nat) (hk : k ≤ 32) :
    pow (twoAdicRoot k) (2 ^ k) = one :=
  GlElem.ext (Papers.zk_goldilocks_poseidon2_fri.twoAdicRoot_pow_eq_one k hk)

theorem twoAdicRoot_half_eq_neg_one (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 32) :
    pow (twoAdicRoot k) (2 ^ (k - 1)) = negOne :=
  GlElem.ext (Papers.zk_goldilocks_poseidon2_fri.twoAdicRoot_half_eq_neg_one k hk1 hk2)

theorem add_self_eq_mul_two (a : GlElem) : add a a = mul two a := by
  apply GlElem.ext
  change (a.val + a.val) % pGl = (2 * a.val) % pGl
  have h : a.val + a.val = 2 * a.val := by omega
  rw [h]

end GlElem

-- ============================================================================
-- Section 7: Quadratic Extension Field `Fp2 := F_{pGl}[u]/(u^2 - 7)`
-- ============================================================================

private theorem pGl_lucas_witness_half_eq_neg_one :
    evalSqChain pGl ((pGl - 1) / 2) pow7SqChain = pGl - 1 := by decide

private theorem seven_pow_half_eq_neg_one :
    glPow 7 ((pGl - 1) / 2) = pGl - 1 := by
  rw [glPow_eq_natPow_mod, ← pow7_eval_eq ((pGl - 1) / 2) (by decide)]
  exact pGl_lucas_witness_half_eq_neg_one

private instance : Std.Associative GlElem.add := ⟨GlElem.add_assoc⟩
private instance : Std.Commutative GlElem.add := ⟨GlElem.add_comm⟩
private instance : Std.Associative GlElem.mul := ⟨GlElem.mul_assoc⟩
private instance : Std.Commutative GlElem.mul := ⟨GlElem.mul_comm⟩

/-- `7` is a quadratic non-residue modulo `pGl`: `x^2 ≠ 7` for all `x ∈ F_{pGl}`. -/
theorem seven_is_qnr (x : GlElem) : GlElem.mul x x ≠ GlElem.seven := by
  intro hsq
  by_cases hx0 : x = GlElem.zero
  · subst hx0
    have hz : GlElem.mul GlElem.zero GlElem.zero = GlElem.zero := GlElem.mul_zero_left _
    rw [hz] at hsq
    exact absurd (congrArg GlElem.val hsq) (by decide)
  · have hflt : glPow x.val (pGl - 1) = 1 := gl_fermat_little x.val (GlElem.val_mod_ne_zero hx0)
    have hsplit : pGl - 1 = 2 * ((pGl - 1) / 2) := by decide
    have hpow2 : glMul x.val x.val = glPow x.val 2 := by
      rw [glPow_eq_natPow_mod]
      unfold glMul
      rw [Nat.pow_two]
    have hxsq : glMul x.val x.val = 7 := congrArg GlElem.val hsq
    have hpow : glPow x.val (pGl - 1) = glPow 7 ((pGl - 1) / 2) := by
      calc glPow x.val (pGl - 1)
          = glPow x.val (2 * ((pGl - 1) / 2)) := congrArg (glPow x.val) hsplit
        _ = glPow (glPow x.val 2) ((pGl - 1) / 2) := glPow_mul x.val 2 ((pGl - 1) / 2)
        _ = glPow (glMul x.val x.val) ((pGl - 1) / 2) := by rw [← hpow2]
        _ = glPow 7 ((pGl - 1) / 2) := by rw [hxsq]
    rw [hflt, seven_pow_half_eq_neg_one] at hpow
    exact absurd hpow (by decide)

/-- Quadratic extension field `Fp2 := F_{pGl}[u] / (u^2 - 7)` (`|Fp2| = pGl^2 ≈ 2^128`). -/
structure Fp2 where
  /-- Constant coefficient in `F_{pGl}`. -/
  c0 : GlElem
  /-- Coefficient of `u` in `F_{pGl}` (where `u^2 = 7`). -/
  c1 : GlElem
  deriving Repr

@[ext] theorem Fp2.ext {a b : Fp2} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; cases h0; cases h1; rfl

instance : DecidableEq Fp2 := fun a b =>
  if h0 : a.c0 = b.c0 then if h1 : a.c1 = b.c1 then isTrue (Fp2.ext h0 h1)
    else isFalse (fun h => h1 (congrArg Fp2.c1 h))
    else isFalse (fun h => h0 (congrArg Fp2.c0 h))

/-- Zero element `0 + 0*u ∈ Fp2`. -/
@[expose] def fp2Zero : Fp2 := ⟨GlElem.zero, GlElem.zero⟩

/-- Multiplicative identity `1 + 0*u ∈ Fp2`. -/
@[expose] def fp2One : Fp2 := ⟨GlElem.one, GlElem.zero⟩

/-- Element `2 + 0*u ∈ Fp2`. -/
@[expose] def fp2Two : Fp2 := ⟨GlElem.two, GlElem.zero⟩

/-- Multiplicative inverse of `2` in `Fp2`. -/
@[expose] def fp2Inv2 : Fp2 := ⟨GlElem.inv2, GlElem.zero⟩

/-- Canonical embedding `F_{pGl} ↪ Fp2` (`x ↦ x + 0*u`). -/
@[expose] def fp2Embed (x : GlElem) : Fp2 := ⟨x, GlElem.zero⟩

instance : Inhabited Fp2 := ⟨fp2Zero⟩

/-- Addition in `Fp2`. -/
@[expose] def fp2Add (a b : Fp2) : Fp2 :=
  ⟨GlElem.add a.c0 b.c0, GlElem.add a.c1 b.c1⟩

/-- Negation in `Fp2`. -/
@[expose] def fp2Neg (a : Fp2) : Fp2 :=
  ⟨GlElem.neg a.c0, GlElem.neg a.c1⟩

/-- Subtraction in `Fp2`. -/
@[expose] def fp2Sub (a b : Fp2) : Fp2 :=
  ⟨GlElem.sub a.c0 b.c0, GlElem.sub a.c1 b.c1⟩

/-- Multiplication in `Fp2 = F_{pGl}[u]/(u^2 - 7)`. -/
@[expose] def fp2Mul (a b : Fp2) : Fp2 :=
  let ac := GlElem.mul a.c0 b.c0
  let bd := GlElem.mul a.c1 b.c1
  let ad := GlElem.mul a.c0 b.c1
  let bc := GlElem.mul a.c1 b.c0
  ⟨GlElem.add ac (GlElem.mul GlElem.seven bd), GlElem.add ad bc⟩

/-- Frobenius conjugate `a.c0 - a.c1 * u` in `Fp2`. -/
@[expose] def fp2Conj (a : Fp2) : Fp2 :=
  ⟨a.c0, GlElem.neg a.c1⟩

/-- Algebraic field norm `N(a) = a.c0^2 - 7 * a.c1^2 ∈ F_{pGl}`. -/
@[expose] def fp2Norm (a : Fp2) : GlElem :=
  GlElem.sub (GlElem.mul a.c0 a.c0) (GlElem.mul GlElem.seven (GlElem.mul a.c1 a.c1))

/-- Multiplicative inverse in `Fp2` (`0⁻¹ = 0`). -/
@[expose] def fp2Inv (a : Fp2) : Fp2 :=
  let ni := GlElem.inv (fp2Norm a)
  ⟨GlElem.mul a.c0 ni, GlElem.mul (GlElem.neg a.c1) ni⟩

theorem fp2Add_comm (a b : Fp2) : fp2Add a b = fp2Add b a :=
  Fp2.ext (GlElem.add_comm _ _) (GlElem.add_comm _ _)

theorem fp2Add_assoc (a b c : Fp2) : fp2Add (fp2Add a b) c = fp2Add a (fp2Add b c) :=
  Fp2.ext (GlElem.add_assoc _ _ _) (GlElem.add_assoc _ _ _)

theorem fp2Add_zero_left (a : Fp2) : fp2Add fp2Zero a = a :=
  Fp2.ext (GlElem.add_zero_left _) (GlElem.add_zero_left _)

theorem fp2Add_zero_right (a : Fp2) : fp2Add a fp2Zero = a :=
  Fp2.ext (GlElem.add_zero_right _) (GlElem.add_zero_right _)

theorem fp2Add_neg_right (a : Fp2) : fp2Add a (fp2Neg a) = fp2Zero :=
  Fp2.ext (GlElem.add_neg_right _) (GlElem.add_neg_right _)

theorem fp2Add_neg_left (a : Fp2) : fp2Add (fp2Neg a) a = fp2Zero :=
  Fp2.ext (GlElem.add_neg_left _) (GlElem.add_neg_left _)

theorem fp2Neg_neg (a : Fp2) : fp2Neg (fp2Neg a) = a :=
  Fp2.ext (GlElem.neg_neg _) (GlElem.neg_neg _)

theorem fp2Sub_eq_add_neg (a b : Fp2) : fp2Sub a b = fp2Add a (fp2Neg b) :=
  Fp2.ext (GlElem.sub_eq_add_neg _ _) (GlElem.sub_eq_add_neg _ _)

theorem fp2Sub_self (a : Fp2) : fp2Sub a a = fp2Zero :=
  Fp2.ext (GlElem.sub_self _) (GlElem.sub_self _)

theorem fp2Add_sub_cancel (a b : Fp2) : fp2Sub (fp2Add a b) b = a :=
  Fp2.ext (GlElem.add_sub_cancel _ _) (GlElem.add_sub_cancel _ _)

theorem fp2Mul_comm (a b : Fp2) : fp2Mul a b = fp2Mul b a := by
  apply Fp2.ext <;> unfold fp2Mul <;> dsimp only <;> ac_rfl

theorem fp2Mul_assoc (a b c : Fp2) : fp2Mul (fp2Mul a b) c = fp2Mul a (fp2Mul b c) := by
  apply Fp2.ext <;> unfold fp2Mul <;> dsimp only <;>
    simp only [GlElem.mul_add_left, GlElem.mul_add_right] <;> ac_rfl

theorem fp2Mul_zero_left (a : Fp2) : fp2Mul fp2Zero a = fp2Zero := by
  apply Fp2.ext <;> unfold fp2Mul fp2Zero <;> simp [GlElem.mul_zero_left, GlElem.mul_zero_right,
    GlElem.add_zero_left]

theorem fp2Mul_zero_right (a : Fp2) : fp2Mul a fp2Zero = fp2Zero := by
  rw [fp2Mul_comm, fp2Mul_zero_left]

theorem fp2Mul_one_left (a : Fp2) : fp2Mul fp2One a = a := by
  apply Fp2.ext <;> unfold fp2Mul fp2One <;>
    simp [GlElem.mul_one_left, GlElem.mul_zero_left, GlElem.mul_zero_right, GlElem.add_zero_right]

theorem fp2Mul_one_right (a : Fp2) : fp2Mul a fp2One = a := by
  rw [fp2Mul_comm, fp2Mul_one_left]

theorem fp2Mul_add_left (a b c : Fp2) :
    fp2Mul a (fp2Add b c) = fp2Add (fp2Mul a b) (fp2Mul a c) := by
  apply Fp2.ext <;> unfold fp2Mul fp2Add <;> dsimp only <;>
    simp only [GlElem.mul_add_left] <;> ac_rfl

theorem fp2Mul_add_right (a b c : Fp2) :
    fp2Mul (fp2Add a b) c = fp2Add (fp2Mul a c) (fp2Mul b c) := by
  rw [fp2Mul_comm, fp2Mul_add_left, fp2Mul_comm c a, fp2Mul_comm c b]

theorem fp2Mul_neg_right (a b : Fp2) : fp2Mul a (fp2Neg b) = fp2Neg (fp2Mul a b) := by
  have hz : fp2Add (fp2Mul a b) (fp2Mul a (fp2Neg b)) = fp2Zero := by
    rw [← fp2Mul_add_left, fp2Add_neg_right, fp2Mul_zero_right]
  have h1 := congrArg (fp2Add (fp2Neg (fp2Mul a b))) hz
  rw [← fp2Add_assoc, fp2Add_neg_left, fp2Add_zero_left, fp2Add_zero_right] at h1
  exact h1

theorem fp2Mul_neg_left (a b : Fp2) : fp2Mul (fp2Neg a) b = fp2Neg (fp2Mul a b) := by
  rw [fp2Mul_comm, fp2Mul_neg_right, fp2Mul_comm]

theorem fp2Mul_sub_left (a b c : Fp2) :
    fp2Mul a (fp2Sub b c) = fp2Sub (fp2Mul a b) (fp2Mul a c) := by
  rw [fp2Sub_eq_add_neg, fp2Mul_add_left, fp2Mul_neg_right, ← fp2Sub_eq_add_neg]

theorem fp2Embed_add (a b : GlElem) : fp2Embed (GlElem.add a b) =
    fp2Add (fp2Embed a) (fp2Embed b) := by
  apply Fp2.ext <;> simp [fp2Embed, fp2Add, GlElem.add_zero_left]

theorem fp2Embed_mul (a b : GlElem) : fp2Embed (GlElem.mul a b) =
    fp2Mul (fp2Embed a) (fp2Embed b) := by
  apply Fp2.ext <;> simp [fp2Embed, fp2Mul, GlElem.mul_zero_left, GlElem.mul_zero_right,
    GlElem.add_zero_right]

theorem fp2Embed_neg (a : GlElem) : fp2Embed (GlElem.neg a) = fp2Neg (fp2Embed a) := by
  apply Fp2.ext
  · rfl
  · exact (GlElem.ext (by decide) : GlElem.zero = GlElem.neg GlElem.zero)

theorem fp2Norm_eq_zero_iff (a : Fp2) : fp2Norm a = GlElem.zero ↔ a = fp2Zero := by
  constructor
  · intro h
    unfold fp2Norm at h
    have hsq : GlElem.mul a.c0 a.c0 = GlElem.mul GlElem.seven (GlElem.mul a.c1 a.c1) :=
      (GlElem.sub_eq_zero_iff _ _).mp h
    by_cases hc1 : a.c1 = GlElem.zero
    · rw [hc1, GlElem.mul_zero_left, GlElem.mul_zero_right] at hsq
      rcases (GlElem.mul_eq_zero_iff a.c0 a.c0).mp hsq with hc0 | hc0 <;>
        exact Fp2.ext hc0 hc1
    · exfalso
      let r := GlElem.mul a.c0 (GlElem.inv a.c1)
      have hr : GlElem.mul r r = GlElem.seven := by
        dsimp only [r]
        rw [GlElem.mul_assoc, ← GlElem.mul_assoc (GlElem.inv a.c1) a.c0 (GlElem.inv a.c1),
            GlElem.mul_comm (GlElem.inv a.c1) a.c0, GlElem.mul_assoc a.c0,
            ← GlElem.mul_assoc a.c0 a.c0, hsq]
        rw [GlElem.mul_assoc GlElem.seven (GlElem.mul a.c1 a.c1)]
        rw [GlElem.mul_assoc a.c1 a.c1, ← GlElem.mul_assoc a.c1 (GlElem.inv a.c1),
            GlElem.mul_inv_right a.c1 hc1, GlElem.mul_one_left,
            GlElem.mul_inv_right a.c1 hc1, GlElem.mul_one_right]
      exact seven_is_qnr r hr
  · intro h; subst h; decide

theorem fp2Mul_fp2Inv_right (a : Fp2) (ha : a ≠ fp2Zero) :
    fp2Mul a (fp2Inv a) = fp2One := by
  have hnz : fp2Norm a ≠ GlElem.zero := fun h => ha ((fp2Norm_eq_zero_iff a).mp h)
  have hni : GlElem.mul (fp2Norm a) (GlElem.inv (fp2Norm a)) = GlElem.one :=
    GlElem.mul_inv_right (fp2Norm a) hnz
  let ni := GlElem.inv (fp2Norm a)
  apply Fp2.ext
  · unfold fp2Mul fp2Inv fp2One; dsimp only
    rw [GlElem.mul_neg_left, GlElem.mul_neg_right, ← GlElem.mul_assoc a.c0 a.c0 ni,
        ← GlElem.mul_assoc a.c1 a.c1 ni,
        GlElem.mul_neg_right GlElem.seven (GlElem.mul (GlElem.mul a.c1 a.c1) ni),
        ← GlElem.mul_assoc GlElem.seven (GlElem.mul a.c1 a.c1) ni,
        ← GlElem.mul_neg_left (GlElem.mul GlElem.seven (GlElem.mul a.c1 a.c1)) ni,
        ← GlElem.mul_add_right, ← GlElem.sub_eq_add_neg]
    exact hni
  · unfold fp2Mul fp2Inv fp2One; dsimp only
    rw [GlElem.mul_neg_left, GlElem.mul_neg_right, ← GlElem.mul_assoc a.c0 a.c1 ni,
        ← GlElem.mul_assoc a.c1 a.c0 ni, GlElem.mul_comm a.c1 a.c0, GlElem.add_neg_left]

theorem fp2Mul_fp2Inv_left (a : Fp2) (ha : a ≠ fp2Zero) :
    fp2Mul (fp2Inv a) a = fp2One := by
  rw [fp2Mul_comm]
  exact fp2Mul_fp2Inv_right a ha

theorem fp2Mul_eq_zero_iff (a b : Fp2) :
    fp2Mul a b = fp2Zero ↔ a = fp2Zero ∨ b = fp2Zero := by
  constructor
  · intro h
    by_cases ha : a = fp2Zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (fp2Mul (fp2Inv a)) h
      rw [← fp2Mul_assoc, fp2Mul_fp2Inv_left a ha, fp2Mul_one_left, fp2Mul_zero_right] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact fp2Mul_zero_left _
    · exact fp2Mul_zero_right _

theorem fp2Mul_cancel_left (a b c : Fp2) (ha : a ≠ fp2Zero)
    (heq : fp2Mul a b = fp2Mul a c) : b = c := by
  have h1 := congrArg (fp2Mul (fp2Inv a)) heq
  rw [← fp2Mul_assoc, ← fp2Mul_assoc, fp2Mul_fp2Inv_left a ha, fp2Mul_one_left,
    fp2Mul_one_left] at h1
  exact h1

theorem fp2Mul_inv2_two (a : Fp2) : fp2Mul fp2Inv2 (fp2Mul fp2Two a) = a := by
  rw [← fp2Mul_assoc]
  have h2 : fp2Mul fp2Inv2 fp2Two = fp2One := by
    apply Fp2.ext <;> unfold fp2Mul fp2Inv2 fp2Two fp2One <;> decide
  rw [h2, fp2Mul_one_left]

theorem fp2Add_self_eq_mul_two (a : Fp2) : fp2Add a a = fp2Mul fp2Two a := by
  apply Fp2.ext <;> unfold fp2Add fp2Mul fp2Two <;> dsimp only <;>
    simp only [GlElem.mul_zero_left, GlElem.mul_zero_right, GlElem.add_zero_right,
      GlElem.add_self_eq_mul_two]

/-- Cardinality bound for `Fp2`: `|Fp2| = pGl^2 > 2^127` (non-vacuous Johnson margin). -/
theorem fp2_card_sq : pGl * pGl > 2 ^ 127 := by decide

end Papers.zk_goldilocks_poseidon2_fri

