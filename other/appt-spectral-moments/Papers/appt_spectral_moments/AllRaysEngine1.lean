module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.Defs
public import Papers.appt_spectral_moments.ConeClipFast
public import Papers.appt_spectral_moments.BernsteinCert
public import Papers.appt_spectral_moments.Order2Master
public import Mathlib.Tactic

/-!
# AllRaysEngine1

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! ### Universal Symbolic Order-2 Certification Engine & Conic Transfer (`AllRaysEngine`)

Provides:
1. Fast Horner-form homogeneous Bernstein strip checkers (`checkBernFast`, `checkBernStrip2`)
   for `s ≥ 0, 0 ≤ x ≤ L0 + c*s` (`c ∈ {1, 2}`) with O(M) kernel evaluation per `s`-row.
2. Generic `Z9` ray parameter extraction (`rayA, rayB, rayC, rayA2, rayB2, rayC2, raySufZ9`)
   with exact real identities linking `rayMoment`, `rayExcessSq`, `rayTrace`, and `Poly2`.
3. Four generic all-real `p ≥ 2` domination theorems:
   - `rayMoment_le_first_of_smallDims` (`n ∈ {3..8}`, exact integer checks)
   - `rayMoment_le_ratioN_of_group2A` (`d ≥ 27`, 73 rays, Pure Master Lemma vs `RAY2(n)`)
   - `rayMoment_le_first_of_group2B` (`d ≥ 27`, 28 rays, Pure Master Lemma vs `RAY1`)
   - `rayMoment_le_max_of_group3` (`d ≥ 27`, 27 rays, generic Order-2 Excess-Square subinterval
   chain)
4. Exact middle-block step decomposition & conic transfer from `listCone rays6` to EVERY
   ordered trace-one spectrum in `K₆(3n)` (and hence every spectrum with `L₁ ≽ 0`) for ALL real `p
   ≥ 2`!
-/

/-! #### 1. Fast Horner Homogeneous Bernstein Strip Evaluator (`L0 + s` and `L0 + 2s`) -/

/-- Difference of two bivariate integer polynomials. -/
def sub2 (p q : Poly2) : Poly2 := add2 p (scale2 (-1) q)

theorem eval2_sub (p q : Poly2) (s x : ℝ) : eval2 (sub2 p q) s x = eval2 p s x - eval2 q s x := by
  simp only [sub2, eval2_add, eval2_scale, Int.cast_neg, Int.cast_one]; ring

/-- All-rays engine definition: `const2`. -/
def const2 (c : ℤ) : Poly2 := [[c]]
/-- All-rays engine definition: `polyD`. -/
def polyD (d0 : ℕ) : Poly2 := [[(d0 : ℤ)], [1]]
/-- All-rays engine definition: `polyK`. -/
def polyK (k0 : ℕ) : Poly2 := [[(k0 : ℤ), 1]]

theorem eval2_const2 (c : ℤ) (s x : ℝ) : eval2 (const2 c) s x = (c : ℝ) := by
  simp [const2, eval2, eval1]

theorem eval2_polyD (d0 : ℕ) (s x : ℝ) : eval2 (polyD d0) s x = (d0 : ℝ) + s := by
  simp [polyD, eval2, eval1]

theorem eval2_polyK (k0 : ℕ) (s x : ℝ) : eval2 (polyK k0) s x = (k0 : ℝ) + x := by
  simp [polyK, eval2, eval1]

/-- O(1) multiplication by `x` (`0 :: row` on each `s`-row). -/
def mulX (p : Poly2) : Poly2 := p.map (fun r => 0 :: r)

/-- O(1) multiplication by `s` (`[] :: p`). -/
def mulS (p : Poly2) : Poly2 := [] :: p

/-- Multiplication by `L = L0 + cS * s` (`cS ∈ {1, 2}`). -/
def mulLC (L0 cS : ℕ) (p : Poly2) : Poly2 :=
  add2 (scale2 (L0 : ℤ) p) (scale2 (cS : ℤ) (mulS p))

/-- Multiplication by `y = L0 + cS * s - x`. -/
def mulYC (L0 cS : ℕ) (p : Poly2) : Poly2 :=
  add2 (mulLC L0 cS p) (scale2 (-1) (mulX p))

theorem eval2_mulX (p : Poly2) (s x : ℝ) : eval2 (mulX p) s x = x * eval2 p s x := by
  induction p with
  | nil => simp [mulX, eval2]
  | cons r rs ih =>
    simp only [mulX, List.map_cons, eval2, eval1, Int.cast_zero, zero_add] at ih ⊢
    rw [ih]; ring

theorem eval2_mulS (p : Poly2) (s x : ℝ) : eval2 (mulS p) s x = s * eval2 p s x := by
  simp [mulS, eval2, eval1]

theorem eval2_mulLC (L0 cS : ℕ) (p : Poly2) (s x : ℝ) :
    eval2 (mulLC L0 cS p) s x = ((L0 : ℝ) + (cS : ℝ) * s) * eval2 p s x := by
  simp only [mulLC, eval2_add, eval2_scale, eval2_mulS, Int.cast_natCast]; ring

theorem eval2_mulYC (L0 cS : ℕ) (p : Poly2) (s x : ℝ) :
    eval2 (mulYC L0 cS p) s x = ((L0 : ℝ) + (cS : ℝ) * s - x) * eval2 p s x := by
  simp only [mulYC, eval2_add, eval2_mulLC, eval2_scale, eval2_mulX, Int.cast_neg,
    Int.cast_one]; ring

/-- All-rays engine definition: `powMulLC`. -/
def powMulLC (L0 cS : ℕ) : ℕ → Poly2 → Poly2
  | 0, p => p
  | n + 1, p => powMulLC L0 cS n (mulLC L0 cS p)

theorem eval2_powMulLC (L0 cS : ℕ) (n : ℕ) (p : Poly2) (s x : ℝ) :
    eval2 (powMulLC L0 cS n p) s x = ((L0 : ℝ) + (cS : ℝ) * s) ^ n * eval2 p s x := by
  induction n generalizing p with
  | zero => simp [powMulLC]
  | succ n ih =>
    simp only [powMulLC, ih, eval2_mulLC, pow_succ']; ring

/-- Fast Horner evaluation of a single homogeneous Bernstein row `∑_{j=0}^{m} cs[j] * x^j *
  y^{m - j}`:
takes `[c_0, c_1, ..., c_m]` and returns `(poly, y^(m+1))` in O(m) operations! -/
def bernRowAux (L0 cS : ℕ) : List ℕ → Poly2 × Poly2
  | [] => ([], [[1]])
  | [c] => ([[(c : ℤ)]], mulYC L0 cS [[1]])
  | c :: cs =>
    let r := bernRowAux L0 cS cs
    (add2 (scale2 (c : ℤ) r.2) (mulX r.1), mulYC L0 cS r.2)

theorem eval2_bernRowAux_snd (L0 cS : ℕ) (cs : List ℕ) (s x : ℝ) :
    eval2 (bernRowAux L0 cS cs).2 s x = ((L0 : ℝ) + (cS : ℝ) * s - x) ^ cs.length := by
  induction cs with
  | nil => simp [bernRowAux, eval2, eval1]
  | cons c cs ih =>
    cases cs with
    | nil => simp [bernRowAux, eval2_mulYC, eval2, eval1]
    | cons c2 cs2 =>
      dsimp only [bernRowAux]
      rw [eval2_mulYC, ih]; simp only [List.length_cons, pow_succ']

theorem eval2_bernRowAux_nonneg (L0 cS : ℕ) (cs : List ℕ) {s x : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ (L0 : ℝ) + (cS : ℝ) * s - x) :
    0 ≤ eval2 (bernRowAux L0 cS cs).1 s x := by
  induction cs with
  | nil => simp [bernRowAux, eval2]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [bernRowAux, eval2, eval1, mul_zero, add_zero]
      exact_mod_cast Nat.zero_le c
    | cons c2 cs2 =>
      simp only [bernRowAux, eval2_add, eval2_scale, eval2_mulX, eval2_bernRowAux_snd]
      have hc : (0 : ℝ) ≤ ((c : ℤ) : ℝ) := by exact_mod_cast Nat.zero_le c
      have h1 : 0 ≤ ((c : ℤ) : ℝ) * ((L0 : ℝ) + (cS : ℝ) * s - x) ^ (c2 :: cs2).length := by
        positivity
      have h2 : 0 ≤ x * eval2 (bernRowAux L0 cS (c2 :: cs2)).1 s x := mul_nonneg hx ih
      linarith

/-- Evaluate `∑_{r} s^r * L^(M - deg_r) * bernRow(rows[r])` where each element of `rows`
is `(padPow, coeffs)` with `padPow : ℕ` and `coeffs : List ℕ`. -/
def bernTable (L0 cS : ℕ) : List (ℕ × List ℕ) → Poly2
  | [] => []
  | (pad, cs) :: rs =>
    add2 (powMulLC L0 cS pad (bernRowAux L0 cS cs).1) (mulS (bernTable L0 cS rs))

theorem eval2_bernTable_nonneg (L0 cS : ℕ) (rows : List (ℕ × List ℕ)) {s x : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ (L0 : ℝ) + (cS : ℝ) * s - x) :
    0 ≤ eval2 (bernTable L0 cS rows) s x := by
  induction rows with
  | nil => simp [bernTable, eval2]
  | cons row rs ih =>
    obtain ⟨pad, cs⟩ := row
    simp only [bernTable, eval2_add, eval2_powMulLC, eval2_mulS]
    have hL : 0 ≤ (L0 : ℝ) + (cS : ℝ) * s := by linarith
    have h1 : 0 ≤ ((L0 : ℝ) + (cS : ℝ) * s) ^ pad * eval2 (bernRowAux L0 cS cs).1 s x :=
      mul_nonneg (pow_nonneg hL pad) (eval2_bernRowAux_nonneg L0 cS cs hx hy)
    have h2 : 0 ≤ s * eval2 (bernTable L0 cS rs) s x := mul_nonneg hs ih
    linarith

/-- Unified decidable Bernstein certificate on `{s ≥ 0, 0 ≤ x ≤ L0 + cS * s}` (`L0 > 0, den > 0`).
When `rows = []`, falls back to direct all-nonnegative coefficient check (for univariate / trivial
polynomials!). -/
structure BernCert where
  /-- Field `elev`. -/
  elev : ℕ
  /-- Field `den`. -/
  den : ℕ
  /-- Field `rows`. -/
  rows : List (ℕ × List ℕ)
  deriving Repr

/-- All-rays engine definition: `poly2AllNonneg`. -/
def poly2AllNonneg (p : Poly2) : Bool :=
  p.all (fun row => row.all (fun c => decide (0 ≤ c)))

theorem eval2_nonneg_of_poly2AllNonneg {p : Poly2} (hok : poly2AllNonneg p = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ eval2 p s x := by
  induction p with
  | nil => simp [eval2]
  | cons r rs ih =>
    simp only [poly2AllNonneg, List.all_cons, Bool.and_eq_true] at hok
    simp only [eval2]
    have hr : 0 ≤ eval1 r x := eval1_nonneg_of_checkUnivarNonneg hok.1 hx
    have hrs : 0 ≤ eval2 rs s x := ih hok.2
    nlinarith

/-- All-rays engine definition: `checkBernFast`. -/
def checkBernFast (L0 cS : ℕ) (target : Poly2) (cert : BernCert) : Bool :=
  if cert.den == 0 then poly2AllNonneg target
  else
    (0 < L0) &&
    (trim2 (powMulLC L0 cS cert.elev (scale2 (cert.den : ℤ) target)) ==
      trim2 (bernTable L0 cS cert.rows))

theorem eval2_nonneg_of_checkBernFast {L0 cS : ℕ} {target : Poly2} {cert : BernCert}
    (hok : checkBernFast L0 cS target cert = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + (cS : ℝ) * s) :
    0 ≤ eval2 target s x := by
  unfold checkBernFast at hok
  split at hok
  · exact eval2_nonneg_of_poly2AllNonneg hok hs hx
  · rename_i hden0
    have hden_pos : 0 < cert.den := Nat.pos_of_ne_zero (by simpa using hden0)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨hL0, heq⟩ := hok
    have heval : eval2 (powMulLC L0 cS cert.elev (scale2 (cert.den : ℤ) target)) s x =
        eval2 (bernTable L0 cS cert.rows) s x := by
      rw [← eval2_trim, heq, eval2_trim]
    simp only [eval2_powMulLC, eval2_scale] at heval
    have hrhs : 0 ≤ eval2 (bernTable L0 cS cert.rows) s x :=
      eval2_bernTable_nonneg L0 cS cert.rows hs hx (sub_nonneg.mpr hxy)
    have hLpos : (0 : ℝ) < ((L0 : ℝ) + (cS : ℝ) * s) ^ cert.elev := by
      have h0 : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hL0
      have : (0 : ℝ) ≤ (cS : ℝ) * s := by positivity
      positivity
    have hdenR : (0 : ℝ) < ((cert.den : ℤ) : ℝ) := by exact_mod_cast hden_pos
    have hfac : 0 < ((L0 : ℝ) + (cS : ℝ) * s) ^ cert.elev * ((cert.den : ℤ) : ℝ) :=
      mul_pos hLpos hdenR
    have hprod : 0 ≤
      (((L0 : ℝ) + (cS : ℝ) * s) ^ cert.elev * ((cert.den : ℤ) : ℝ)) * eval2 target s x := by
      linarith
    exact nonneg_of_mul_nonneg_right hprod hfac

/-! #### 2. `Z9` Ray Parameters & Universal Block Identities -/

/-- Decidable check that all nine coordinates of a `Z9` vector are nonnegative. -/
def Z9.isNonneg (z : Z9) : Bool :=
  decide (0 ≤ z.c0) && decide (0 ≤ z.c1) && decide (0 ≤ z.c2) &&
  decide (0 ≤ z.c3) && decide (0 ≤ z.c4) && decide (0 ≤ z.c5) &&
  decide (0 ≤ z.c6) && decide (0 ≤ z.c7) && decide (0 ≤ z.c8)

/-- All-rays engine definition: `Z9.toNatVec`. -/
def Z9.toNatVec (z : Z9) : Fin 9 → ℕ :=
  ![z.c0.toNat, z.c1.toNat, z.c2.toNat, z.c3.toNat, z.c4.toNat,
    z.c5.toNat, z.c6.toNat, z.c7.toNat, z.c8.toNat]

/-- All-rays engine definition: `Z9.s8`. -/
def Z9.s8 (z : Z9) : ℤ := z.c8
/-- All-rays engine definition: `Z9.s7`. -/
def Z9.s7 (z : Z9) : ℤ := z.c7 + z.s8
/-- All-rays engine definition: `Z9.s6`. -/
def Z9.s6 (z : Z9) : ℤ := z.c6 + z.s7
/-- All-rays engine definition: `Z9.s5`. -/
def Z9.s5 (z : Z9) : ℤ := z.c5 + z.s6
/-- All-rays engine definition: `Z9.s4`. -/
def Z9.s4 (z : Z9) : ℤ := z.c4 + z.s5
/-- All-rays engine definition: `Z9.s3`. -/
def Z9.s3 (z : Z9) : ℤ := z.c3 + z.s4
/-- All-rays engine definition: `Z9.s2`. -/
def Z9.s2 (z : Z9) : ℤ := z.c2 + z.s3
/-- All-rays engine definition: `Z9.s1`. -/
def Z9.s1 (z : Z9) : ℤ := z.c1 + z.s2
/-- All-rays engine definition: `Z9.s0`. -/
def Z9.s0 (z : Z9) : ℤ := z.c0 + z.s1

/-- All-rays engine definition: `Z9.sufAt`. -/
def Z9.sufAt (z : Z9) : Fin 9 → ℤ
  | ⟨0, _⟩ => z.s0
  | ⟨1, _⟩ => z.s1
  | ⟨2, _⟩ => z.s2
  | ⟨3, _⟩ => z.s3
  | ⟨4, _⟩ => z.s4
  | ⟨5, _⟩ => z.s5
  | ⟨6, _⟩ => z.s6
  | ⟨7, _⟩ => z.s7
  | ⟨8, _⟩ => z.s8

/-- All-rays engine definition: `Z9.A`. -/
def Z9.A (z : Z9) : ℤ := z.s3
/-- All-rays engine definition: `Z9.B`. -/
def Z9.B (z : Z9) : ℤ := z.c2
/-- All-rays engine definition: `Z9.C`. -/
def Z9.C (z : Z9) : ℤ := z.c0 + 2 * z.c1 - 5 * z.c3 - 4 * z.c4 - 3 * z.c5 - 2 * z.c6 - z.c7
/-- All-rays engine definition: `Z9.a2`. -/
def Z9.a2 (z : Z9) : ℤ := z.s3 * z.s3
/-- All-rays engine definition: `Z9.b2`. -/
def Z9.b2 (z : Z9) : ℤ := z.s2 * z.s2 - z.s3 * z.s3
/-- All-rays engine definition: `Z9.c2c`. -/
def Z9.c2c (z : Z9) : ℤ :=
  z.s0 * z.s0 + z.s1 * z.s1 - 2 * (z.s2 * z.s2) - 5 * (z.s3 * z.s3) +
  z.s4 * z.s4 + z.s5 * z.s5 + z.s6 * z.s6 + z.s7 * z.s7 + z.s8 * z.s8

theorem Z9.toNatVec_cast {z : Z9} (hz : z.isNonneg = true) (r : Fin 9) :
    ((z.toNatVec r : ℕ) : ℝ) = (z.toZVec r : ℝ) := by
  simp only [Z9.isNonneg, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hz
  fin_cases r <;> simp only [Z9.toNatVec, Z9.toZVec] <;>
    exact_mod_cast Int.toNat_of_nonneg (by assumption)

theorem Z9.raySuf_eq {z : Z9} (hz : z.isNonneg = true) (r : Fin 9) :
    ((raySuf z.toNatVec r : ℕ) : ℝ) = (z.sufAt r : ℝ) := by
  simp only [raySuf, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.sum_univ_zero, add_zero]
  have hcast := fun j : Fin 9 => z.toNatVec_cast hz j
  fin_cases r <;>
    simp [Z9.sufAt, Z9.s0, Z9.s1, Z9.s2, Z9.s3, Z9.s4, Z9.s5, Z9.s6, Z9.s7, Z9.s8,
      hcast, Z9.toZVec]

theorem Z9.rayTrace_eq {z : Z9} (hz : z.isNonneg = true) {d k : ℕ} (hd : 9 ≤ d) (_hk1 : 3 ≤ k)
    (_hk2 : k ≤ d - 6) :
    ((rayTrace z.toNatVec d k : ℕ) : ℝ) =
      (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ) := by
  dsimp only [rayTrace]
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_mul, z.toNatVec_cast hz]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  dsimp [posVec, Z9.toZVec, Z9.A, Z9.B, Z9.C, Z9.s3, Z9.s4, Z9.s5, Z9.s6, Z9.s7, Z9.s8]
  have hs5 : ((d - 5 : ℕ) : ℝ) = (d : ℝ) - 5 := Nat.cast_sub (by omega)
  have hs4 : ((d - 4 : ℕ) : ℝ) = (d : ℝ) - 4 := Nat.cast_sub (by omega)
  have hs3 : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := Nat.cast_sub (by omega)
  have hs2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  have hs1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs5, hs4, hs3, hs2, hs1]
  push_cast; ring

theorem blockMult_sum_eq {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) :
    ∑ r : Fin 9, (blockMult d k r : ℝ) = (d : ℝ) := by
  have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  dsimp [blockMult]
  rw [hk2', hdk]
  push_cast; ring

theorem Z9.block_suf_sum_eq {z : Z9} (hz : z.isNonneg = true) {d k : ℕ} (hd : 9 ≤ d) (hk1 : 3 ≤ k)
    (hk2 : k ≤ d - 6) :
    ∑ r : Fin 9, (blockMult d k r : ℝ) * ((raySuf z.toNatVec r : ℕ) : ℝ) =
      (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ) := by
  have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  simp_rw [z.raySuf_eq hz]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  dsimp [blockMult, Z9.sufAt, Z9.A, Z9.B, Z9.C,
    Z9.s0, Z9.s1, Z9.s2, Z9.s3, Z9.s4, Z9.s5, Z9.s6, Z9.s7, Z9.s8]
  rw [hk2', hdk]
  push_cast; ring

theorem Z9.block_suf_sq_sum_eq {z : Z9} (hz : z.isNonneg = true) {d k : ℕ} (hd : 9 ≤
  d) (hk1 : 3 ≤ k)
    (hk2 : k ≤ d - 6) :
    ∑ r : Fin 9, (blockMult d k r : ℝ) * (((raySuf z.toNatVec r : ℕ) : ℝ) ^ 2) =
      (z.a2 : ℝ) * (d : ℝ) + (z.b2 : ℝ) * (k : ℝ) + (z.c2c : ℝ) := by
  have hk2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  simp_rw [z.raySuf_eq hz]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  dsimp [blockMult, Z9.sufAt, Z9.a2, Z9.b2, Z9.c2c]
  rw [hk2', hdk]
  push_cast; ring

theorem Z9.sufAt_le_s0 {z : Z9} (hz : z.isNonneg = true) (r : Fin 9) :
    (z.sufAt r : ℝ) ≤ (z.s0 : ℝ) := by
  simp only [Z9.isNonneg, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hz
  have hc0 : (0 : ℝ) ≤ (z.c0 : ℝ) := by exact_mod_cast h0
  have hc1 : (0 : ℝ) ≤ (z.c1 : ℝ) := by exact_mod_cast h1
  have hc2 : (0 : ℝ) ≤ (z.c2 : ℝ) := by exact_mod_cast h2
  have hc3 : (0 : ℝ) ≤ (z.c3 : ℝ) := by exact_mod_cast h3
  have hc4 : (0 : ℝ) ≤ (z.c4 : ℝ) := by exact_mod_cast h4
  have hc5 : (0 : ℝ) ≤ (z.c5 : ℝ) := by exact_mod_cast h5
  have hc6 : (0 : ℝ) ≤ (z.c6 : ℝ) := by exact_mod_cast h6
  have hc7 : (0 : ℝ) ≤ (z.c7 : ℝ) := by exact_mod_cast h7
  fin_cases r <;>
    simp only [Z9.sufAt, Z9.s0, Z9.s1, Z9.s2, Z9.s3, Z9.s4, Z9.s5, Z9.s6, Z9.s7, Z9.s8] <;>
    push_cast <;> linarith

/-- Pure Master Lemma bridge: if a nonnegative `Z9` ray has positive trace `T`, top eigenvalue
`s0 / T ≤ 3 / (d + 2)`, and purity `N2 / T^2 ≤ (d + 8) / (d + 2)^2`, then
`rayMoment z.toNatVec d k p ≤ firstMoment d p` for EVERY real `p ≥ 2`! -/
theorem rayMoment_le_first_of_purity {z : Z9} (hz : z.isNonneg = true) {d k : ℕ}
    (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6)
    (hTpos : (0 : ℝ) < (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (htop : (z.s0 : ℝ) * ((d : ℝ) + 2) ≤
      3 * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)))
    (hpur : ((z.a2 : ℝ) * (d : ℝ) + (z.b2 : ℝ) * (k : ℝ) + (z.c2c : ℝ)) * ((d : ℝ) + 2) ^ 2 ≤
      ((d : ℝ) + 8) * ((z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) ^ 2)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec d k p ≤ firstMoment d p := by
  set T : ℝ := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
  have hT_eq : ((rayTrace z.toNatVec d k : ℕ) : ℝ) = T := z.rayTrace_eq hz hd hk1 hk2
  let w : Fin 9 → ℝ := fun r => (blockMult d k r : ℝ)
  let x : Fin 9 → ℝ := fun r => ((raySuf z.toNatVec r : ℕ) : ℝ) / T
  let w1 : Fin 2 → ℝ := ![1, (d : ℝ) - 1]
  let x1 : Fin 2 → ℝ := ![3 / ((d : ℝ) + 2), 1 / ((d : ℝ) + 2)]
  have hL : rayMoment z.toNatVec d k p = ∑ r : Fin 9, w r * (x r) ^ p := by
    dsimp only [rayMoment, w, x]; simp_rw [hT_eq]
  have hR : firstMoment d p = ∑ i : Fin 2, w1 i * (x1 i) ^ p := by
    dsimp only [firstMoment]
    rw [Fin.sum_univ_two]; dsimp [w1, x1]
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    rw [Real.div_rpow (by norm_num) hd2.le, Real.div_rpow (by norm_num) hd2.le,
      Real.one_rpow]; ring
  rw [hL, hR]
  have hx1_bnd : ∀ i : Fin 2, 0 ≤ x1 i ∧ x1 i ≤ 3 / ((d : ℝ) + 2) := fun i => by
    fin_cases i
    · exact ⟨by dsimp [x1]; positivity, le_rfl⟩
    · dsimp [x1]; refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hx_bnd : ∀ r : Fin 9, 0 ≤ x r ∧ x r ≤ 3 / ((d : ℝ) + 2) := fun r => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hTpos.le, ?_⟩
    dsimp only [x]
    rw [z.raySuf_eq hz r, div_le_div_iff₀ hTpos (by positivity)]
    have hsr := z.sufAt_le_s0 hz r
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    nlinarith
  have hsum_wx : ∑ r : Fin 9, w r * x r = 1 := by
    have : ∀ r : Fin 9, w r * x r = (w r * ((raySuf z.toNatVec r : ℕ) : ℝ)) / T := fun r => by
      dsimp only [x]; ring
    simp_rw [this, ← Finset.sum_div]
    rw [z.block_suf_sum_eq hz hd hk1 hk2, div_self hTpos.ne']
  have hsum_wx2 : ∑ r : Fin 9, w r * (x r) ^ 2 ≤
      1 * (3 / ((d : ℝ) + 2)) ^ 2 + ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) ^ 2 := by
    have : ∀ r : Fin 9,
      w r * (x r) ^ 2 = (w r * ((raySuf z.toNatVec r : ℕ) : ℝ) ^ 2) / T ^ 2 := fun r => by
      dsimp only [x]; rw [div_pow, mul_div_assoc]
    simp_rw [this, ← Finset.sum_div]
    rw [z.block_suf_sq_sum_eq hz hd hk1 hk2]
    have hR2 : 1 * (3 / ((d : ℝ) + 2)) ^ 2 + ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) ^ 2 =
        ((d : ℝ) + 8) / ((d : ℝ) + 2) ^ 2 := by
      field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
    rw [hR2, div_le_div_iff₀ (sq_pos_of_pos hTpos) (by positivity)]
    exact hpur
  have hd9 : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdom : ∀ t : ℝ, 0 ≤ t → t ≤ 3 / ((d : ℝ) + 2) →
      ∑ r : Fin 9, w r * (max (x r - t) 0) ^ 2 ≤
        (1 - 0) * (∑ i : Fin 2, w1 i * (max (x1 i - t) 0) ^ 2) +
          0 * (∑ i : Fin 2, w1 i * (max (x1 i - t) 0) ^ 2) := by
    intro t ht _
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    have hm :=
      excessSq_le_two_level w x 1 ((d : ℝ) - 1) (3 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 2)) (d : ℝ)
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
      (by positivity) (by norm_num) (by linarith)
      (fun r => Nat.cast_nonneg _) (blockMult_sum_eq hd hk1 hk2) hsum_wx hx_bnd
      (by ring) (by field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring) hsum_wx2 t ht
    rw [Fin.sum_univ_two]; dsimp [w1, x1]; exact hm
  have hmain := rpow_sum_le_of_excessSq_le w x w1 x1 w1 x1 (3 / ((d : ℝ) + 2)) 0
    (by positivity) hx_bnd hx1_bnd hx1_bnd hdom p hp
  linarith

/-- Pure Master Lemma bridge against `ratioMoment (3*n) n p` (`a = 3/(2d), b = 3/(4d),
  m_2 = 9/(8d)`):
handles ALL 73 Group-2A rays simultaneously for ALL `n ≥ 9` (`d = 3n ≥ 27`) and ALL real `p ≥ 2`! -/
theorem rayMoment_le_ratioN_of_purity {z : Z9} (hz : z.isNonneg = true) {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    (hTpos : (0 : ℝ) < (z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ))
    (htop : 2 * (z.s0 : ℝ) * ((3 * n : ℕ) : ℝ) ≤
      3 * ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)))
    (hpur : 8 * ((3 * n : ℕ) : ℝ) * ((z.a2 : ℝ) * ((3 * n : ℕ) : ℝ) + (z.b2 : ℝ) * (k : ℝ) +
      (z.c2c : ℝ)) ≤
      9 * ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) ^ 2)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ ratioMoment (3 * n) n p := by
  set d : ℕ := 3 * n
  have hd : 9 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (d : ℝ) = 3 * (n : ℝ) := by dsimp only [d]; push_cast; ring
  set T : ℝ := (z.A : ℝ) * (d : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)
  have hT_eq : ((rayTrace z.toNatVec d k : ℕ) : ℝ) = T := z.rayTrace_eq hz hd hk1 hk2
  let w : Fin 9 → ℝ := fun r => (blockMult d k r : ℝ)
  let x : Fin 9 → ℝ := fun r => ((raySuf z.toNatVec r : ℕ) : ℝ) / T
  let w2 : Fin 2 → ℝ := ![(n : ℝ), 2 * (n : ℝ)]
  let x2 : Fin 2 → ℝ := ![3 / (2 * (d : ℝ)), 3 / (4 * (d : ℝ))]
  have hL : rayMoment z.toNatVec d k p = ∑ r : Fin 9, w r * (x r) ^ p := by
    dsimp only [rayMoment, w, x]; simp_rw [hT_eq]
  have hR : ratioMoment d n p = ∑ i : Fin 2, w2 i * (x2 i) ^ p := by
    dsimp only [ratioMoment]
    rw [Fin.sum_univ_two]; dsimp [w2, x2]
    have h4n : ((d : ℝ) + (n : ℝ)) = 4 * (n : ℝ) := by linarith
    have h2n : ((d : ℝ) - (n : ℝ)) = 2 * (n : ℝ) := by linarith
    have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by linarith
    have hx2a : 3 / (2 * (d : ℝ)) = 2 / (4 * (n : ℝ)) := by
      field_simp [hd_pos.ne', h4n_pos.ne']; linarith
    have hx2b : 3 / (4 * (d : ℝ)) = 1 / (4 * (n : ℝ)) := by
      field_simp [hd_pos.ne', h4n_pos.ne']; linarith
    rw [h4n, h2n, hx2a, hx2b, Real.div_rpow (by norm_num) h4n_pos.le,
        Real.div_rpow (by norm_num) h4n_pos.le, Real.one_rpow]; ring
  rw [hL, hR]
  have hx2_bnd : ∀ i : Fin 2, 0 ≤ x2 i ∧ x2 i ≤ 3 / (2 * (d : ℝ)) := fun i => by
    fin_cases i
    · exact ⟨by dsimp [x2]; positivity, le_rfl⟩
    · dsimp [x2]; refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hx_bnd : ∀ r : Fin 9, 0 ≤ x r ∧ x r ≤ 3 / (2 * (d : ℝ)) := fun r => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hTpos.le, ?_⟩
    dsimp only [x]
    rw [z.raySuf_eq hz r, div_le_div_iff₀ hTpos (by positivity)]
    have hsr := z.sufAt_le_s0 hz r
    nlinarith
  have hsum_wx : ∑ r : Fin 9, w r * x r = 1 := by
    have : ∀ r : Fin 9, w r * x r = (w r * ((raySuf z.toNatVec r : ℕ) : ℝ)) / T := fun r => by
      dsimp only [x]; ring
    simp_rw [this, ← Finset.sum_div]
    rw [z.block_suf_sum_eq hz hd hk1 hk2, div_self hTpos.ne']
  have hsum_wx2 : ∑ r : Fin 9, w r * (x r) ^ 2 ≤
      (n : ℝ) * (3 / (2 * (d : ℝ))) ^ 2 + (2 * (n : ℝ)) * (3 / (4 * (d : ℝ))) ^ 2 := by
    have : ∀ r : Fin 9,
      w r * (x r) ^ 2 = (w r * ((raySuf z.toNatVec r : ℕ) : ℝ) ^ 2) / T ^ 2 := fun r => by
      dsimp only [x]; rw [div_pow, mul_div_assoc]
    simp_rw [this, ← Finset.sum_div]
    rw [z.block_suf_sq_sum_eq hz hd hk1 hk2]
    have hR2 : (n : ℝ) * (3 / (2 * (d : ℝ))) ^ 2 + (2 * (n : ℝ)) * (3 / (4 * (d : ℝ))) ^ 2 =
        9 / (8 * (d : ℝ)) := by
      field_simp [hd_pos.ne']; nlinarith
    rw [hR2, div_le_div_iff₀ (sq_pos_of_pos hTpos) (by positivity)]
    linarith
  have hdom : ∀ t : ℝ, 0 ≤ t → t ≤ 3 / (2 * (d : ℝ)) →
      ∑ r : Fin 9, w r * (max (x r - t) 0) ^ 2 ≤
        (1 - 0) * (∑ i : Fin 2, w2 i * (max (x2 i - t) 0) ^ 2) +
          0 * (∑ i : Fin 2, w2 i * (max (x2 i - t) 0) ^ 2) := by
    intro t ht _
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    have hm :=
      excessSq_le_two_level w x (n : ℝ) (2 * (n : ℝ)) (3 / (2 * (d : ℝ))) (3 / (4 *
      (d : ℝ))) (d : ℝ)
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
      (by positivity) (Nat.cast_nonneg n) (by positivity)
      (fun r => Nat.cast_nonneg _) (blockMult_sum_eq hd hk1 hk2) hsum_wx hx_bnd
      (by linarith) (by field_simp [hd_pos.ne']; linarith) hsum_wx2 t ht
    rw [Fin.sum_univ_two]; dsimp [w2, x2]; exact hm
  have hmain := rpow_sum_le_of_excessSq_le w x w2 x2 w2 x2 (3 / (2 * (d : ℝ))) 0
    (by positivity) hx_bnd hx2_bnd hx2_bnd hdom p hp
  linarith

/-! #### 3. Decidable Checkers for Small Dims (`n ∈ 3..8`), Group 2A (73 rays), Group 2B (28 rays)
-/

/-- Decidable check of the second-moment bound for ray `z` at dimension `d` and jump `k`. -/
def checkSmallDimAt (z : Z9) (d k : ℕ) : Bool :=
  let dz : ℤ := (d : ℤ)
  let kz : ℤ := (k : ℤ)
  let T := z.A * dz + z.B * kz + z.C
  let N2 := z.a2 * dz + z.b2 * kz + z.c2c
  decide (0 < T) &&
  decide (z.s0 * (dz + 2) ≤ 3 * T) &&
  decide (N2 * (dz + 2) * (dz + 2) ≤ (dz + 8) * T * T)

/-- All-rays engine definition: `checkSmallDims`. -/
def checkSmallDims (z : Z9) : Bool :=
  z.isNonneg &&
  ([3, 4, 5, 6, 7, 8] : List ℕ).all (fun n =>
    let d := 3 * n
    (List.range (d - 8)).all (fun j => checkSmallDimAt z d (3 + j)))

theorem rayMoment_le_first_of_smallDims {z : Z9} (hok : checkSmallDims z = true)
    {n k : ℕ} (hn3 : 3 ≤ n) (hn8 : n ≤ 8) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ firstMoment (3 * n) p := by
  simp only [checkSmallDims, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hz, hall⟩ := hok
  have hn_mem : n ∈ ([3, 4, 5, 6, 7, 8] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hk_mem : k - 3 ∈ List.range (3 * n - 8) := by rw [List.mem_range]; omega
  have hchk := hall n hn_mem (k - 3) hk_mem
  rw [show 3 + (k - 3) = k by omega] at hchk
  simp only [checkSmallDimAt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hT, htop⟩, hpur⟩ := hchk
  apply rayMoment_le_first_of_purity hz (by omega) hk1 hk2
  · exact_mod_cast hT
  · exact_mod_cast htop
  · have hpurR : ((z.a2 : ℝ) * ((3 * n : ℕ) : ℝ) + (z.b2 : ℝ) * (k : ℝ) + (z.c2c : ℝ)) *
        (((3 * n : ℕ) : ℝ) + 2) * (((3 * n : ℕ) : ℝ) + 2) ≤
        (((3 * n : ℕ) : ℝ) + 8) * ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) +
          (z.C : ℝ)) *
          ((z.A : ℝ) * ((3 * n : ℕ) : ℝ) + (z.B : ℝ) * (k : ℝ) + (z.C : ℝ)) := by
      exact_mod_cast hpur
    rw [sq, sq]; linarith
  · exact hp

/-- Group 2A (`d ≥ 27`, 73 rays): Pure Master Lemma vs `ratioMoment (3*n) n p`. -/
def group2APoly (z : Z9) : Poly2 :=
  let pd := polyD 27
  let pk := polyK 3
  let pT := add2 (add2 (scale2 z.A pd) (scale2 z.B pk)) (const2 z.C)
  let pN2 := add2 (add2 (scale2 z.a2 pd) (scale2 z.b2 pk)) (const2 z.c2c)
  sub2 (scale2 9 (mul2 pT pT)) (scale2 8 (mul2 pd pN2))

/-- All-rays engine definition: `checkGroup2A`. -/
def checkGroup2A (z : Z9) (cert : BernCert) : Bool :=
  z.isNonneg &&
  decide (0 < z.A) && decide (0 ≤ z.B) &&
  decide (0 < 27 * z.A + 3 * z.B + z.C) &&
  decide (2 * z.s0 ≤ 3 * z.A) &&
  decide (2 * z.s0 * 27 ≤ 3 * (27 * z.A + 3 * z.B + z.C)) &&
  checkBernFast 18 1 (group2APoly z) cert

theorem rayMoment_le_ratioN_of_group2A {z : Z9} {cert : BernCert}
    (hok : checkGroup2A z cert = true)
    {n k : ℕ} (hn : 9 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ ratioMoment (3 * n) n p := by
  simp only [checkGroup2A, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hz, hA⟩, hB⟩, hT27⟩, htop_slope⟩, htop_base⟩, hbern⟩ := hok
  set s : ℝ := ((3 * n : ℕ) : ℝ) - 27
  set x : ℝ := (k : ℝ) - 3
  have hs : 0 ≤ s := by
    dsimp only [s]
    have h27 : (27 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 27 ≤ 3 * n)
    linarith
  have hx : 0 ≤ x := by
    dsimp only [x]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hxy : x ≤ (18 : ℝ) + (1 : ℕ) * s := by
    dsimp only [s, x]; have : (k : ℝ) ≤ ((3 * n : ℕ) : ℝ) - 6 := by
      have : k + 6 ≤ 3 * n := by omega
      have h' : (k : ℝ) + 6 ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    simp only [Nat.cast_one, one_mul]; linarith
  have hd_eq : (27 : ℝ) + s = ((3 * n : ℕ) : ℝ) := by dsimp only [s]; ring
  have hk_eq : (3 : ℝ) + x = (k : ℝ) := by dsimp only [x]; ring
  have hAR : (0 : ℝ) < (z.A : ℝ) := by exact_mod_cast hA
  have hBR : (0 : ℝ) ≤ (z.B : ℝ) := by exact_mod_cast hB
  have hT27R : (0 : ℝ) < 27 * (z.A : ℝ) + 3 * (z.B : ℝ) + (z.C : ℝ) := by exact_mod_cast hT27
  have hts : 2 * (z.s0 : ℝ) ≤ 3 * (z.A : ℝ) := by exact_mod_cast htop_slope
  have htb : 2 * (z.s0 : ℝ) * 27 ≤ 3 * (27 * (z.A : ℝ) + 3 * (z.B : ℝ) + (z.C : ℝ)) := by
    exact_mod_cast htop_base
  have hQ := eval2_nonneg_of_checkBernFast hbern hs hx hxy
  simp only [group2APoly, eval2_sub, eval2_scale, eval2_mul, eval2_add, eval2_polyD, eval2_polyK,
    eval2_const2, Nat.cast_ofNat, Int.cast_ofNat, hd_eq, hk_eq] at hQ
  apply rayMoment_le_ratioN_of_purity hz (by omega) hk1 hk2
  · nlinarith
  · nlinarith
  · rw [sq]; linarith
  · exact hp

/-- Group 2B (`d ≥ 27`, `B = 0`, 28 rays): Pure Master Lemma vs `firstMoment (3*n) p`. -/
def group2BPoly (z : Z9) : Poly2 :=
  let pd := polyD 27
  let pT := add2 (scale2 z.A pd) (const2 z.C)
  let pN2 := add2 (scale2 z.a2 pd) (const2 z.c2c)
  let pd8 := add2 pd (const2 8)
  let pd2 := add2 pd (const2 2)
  sub2 (mul2 pd8 (mul2 pT pT)) (mul2 (mul2 pd2 pd2) pN2)

/-- All-rays engine definition: `checkGroup2B`. -/
def checkGroup2B (z : Z9) : Bool :=
  z.isNonneg &&
  (z.c2 == 0) &&
  decide (0 < z.A) &&
  decide (0 < 27 * z.A + z.C) &&
  decide (z.s0 ≤ 3 * z.A) &&
  decide (z.s0 * 29 ≤ 3 * (27 * z.A + z.C)) &&
  poly2AllNonneg (group2BPoly z)

theorem rayMoment_le_first_of_group2B {z : Z9} (hok : checkGroup2B z = true)
    {n k : ℕ} (hn : 9 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    {p : ℝ} (hp : 2 ≤ p) :
    rayMoment z.toNatVec (3 * n) k p ≤ firstMoment (3 * n) p := by
  simp only [checkGroup2B, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hz, hB0⟩, hA⟩, hT27⟩, htop_slope⟩, htop_base⟩, hpoly⟩ := hok
  set s : ℝ := ((3 * n : ℕ) : ℝ) - 27
  have hs : 0 ≤ s := by
    dsimp only [s]
    have h27 : (27 : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 27 ≤ 3 * n)
    linarith
  have hd_eq : (27 : ℝ) + s = ((3 * n : ℕ) : ℝ) := by dsimp only [s]; ring
  have hBR : (z.B : ℝ) = 0 := by dsimp only [Z9.B]; exact_mod_cast hB0
  have hAR : (0 : ℝ) < (z.A : ℝ) := by exact_mod_cast hA
  have hT27R : (0 : ℝ) < 27 * (z.A : ℝ) + (z.C : ℝ) := by exact_mod_cast hT27
  have hts : (z.s0 : ℝ) ≤ 3 * (z.A : ℝ) := by exact_mod_cast htop_slope
  have htb : (z.s0 : ℝ) * 29 ≤ 3 * (27 * (z.A : ℝ) + (z.C : ℝ)) := by exact_mod_cast htop_base
  have hP1 := eval2_nonneg_of_poly2AllNonneg hpoly hs le_rfl
  simp only [group2BPoly, eval2_sub, eval2_mul, eval2_add, eval2_scale, eval2_polyD, eval2_const2,
    Nat.cast_ofNat, Int.cast_ofNat, hd_eq] at hP1
  apply rayMoment_le_first_of_purity hz (by omega) hk1 hk2
  · rw [hBR, zero_mul, add_zero]; nlinarith
  · rw [hBR, zero_mul, add_zero]; nlinarith
  · rw [hBR, zero_mul, add_zero]
    have hb20 : (z.b2 : ℝ) = 0 := by
      dsimp only [Z9.b2, Z9.s2]; rw [hB0]; norm_num
    rw [hb20, zero_mul, add_zero, sq, sq]
    linarith
  · exact hp


end APPTAllP

end

end Papers.appt_spectral_moments
