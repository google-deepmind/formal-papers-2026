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

public import Mathlib.Tactic

/-!
# BernsteinCert

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! ### Exact Integer Bivariate Polynomial & Homogeneous Bernstein Strip Certificate Checker

A bivariate polynomial `p : List (List ℤ)` in `(s, x)` encodes
`∑ i, ∑ j, (p[i][j] : ℝ) * s^i * x^j`.

Given `L0 : ℕ` and any real `s ≥ 0`, `x ≥ 0`, `y ≥ 0` with `x + y = (L0 : ℝ) + s`
(for example `s = d - d0 ≥ 0`, `x = k - k0 ≥ 0`, `y = d - 6 - k ≥ 0`, `L0 = d0 - 6 - k0`):
if `(L0 + s)^M * den * target(s, x) = ∑ (r, cs) ∈ rows, s^r * ∑ j, cs[j] * x^j * (L0 + s - x)^(M -
j)`
as exact polynomials in `ℤ[s, x]` with `den > 0` and all `cs[j] : ℕ` (nonnegative!), then
`0 ≤ target(s, x)` holds identically on the entire infinite strip!
-/

/-- Univariate polynomial in `x` over `ℤ`, stored as coefficient list `[c₀, c₁, ...]`. -/
abbrev Poly1 := List ℤ

/-- Bivariate polynomial in `(s, x)` over `ℤ`, stored as `[row₀(x), row₁(x), ...]`. -/
abbrev Poly2 := List Poly1

/-- Bernstein certificate definition: `eval1`. -/
def eval1 : Poly1 → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * eval1 cs x

/-- Bernstein certificate definition: `eval2`. -/
def eval2 : Poly2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, s, x => eval1 r x + s * eval2 rs s x

/-- Bernstein certificate definition: `add1`. -/
def add1 : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: add1 ps qs

/-- Bernstein certificate definition: `scale1`. -/
def scale1 (c : ℤ) : Poly1 → Poly1 := List.map (c * ·)

/-- Bernstein certificate definition: `mul1`. -/
def mul1 : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: ps, q => add1 (scale1 a q) (0 :: mul1 ps q)

/-- Bernstein certificate definition: `add2`. -/
def add2 : Poly2 → Poly2 → Poly2
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => add1 a b :: add2 ps qs

/-- Bernstein certificate definition: `scale2`. -/
def scale2 (c : ℤ) : Poly2 → Poly2 := List.map (scale1 c)

/-- Bernstein certificate definition: `mul2`. -/
def mul2 : Poly2 → Poly2 → Poly2
  | [], _ => []
  | r :: ps, q => add2 (q.map (mul1 r)) ([] :: mul2 ps q)

/-- Bernstein certificate definition: `pow2`. -/
def pow2 (p : Poly2) : ℕ → Poly2
  | 0 => [[1]]
  | n + 1 => mul2 p (pow2 p n)

/-- Bernstein certificate definition: `trim1`. -/
def trim1 : Poly1 → Poly1
  | [] => []
  | c :: cs =>
    match trim1 cs with
    | [] => if c == 0 then [] else [c]
    | t => c :: t

/-- Bernstein certificate definition: `trim2`. -/
def trim2 : Poly2 → Poly2
  | [] => []
  | r :: rs =>
    let r' := trim1 r
    match trim2 rs with
    | [] => if r'.isEmpty then [] else [r']
    | t => r' :: t

theorem eval1_add (p q : Poly1) (x : ℝ) : eval1 (add1 p q) x = eval1 p x + eval1 q x := by
  induction p generalizing q with
  | nil => simp [add1, eval1]
  | cons a ps ih =>
    cases q with
    | nil => simp [add1, eval1]
    | cons b qs => simp [add1, eval1, ih]; ring

theorem eval1_scale (c : ℤ) (p : Poly1) (x : ℝ) : eval1 (scale1 c p) x = (c : ℝ) * eval1 p x := by
  induction p with
  | nil => simp [scale1, eval1]
  | cons a ps ih =>
    change eval1 ((c * a) :: scale1 c ps) x = (c : ℝ) * eval1 (a :: ps) x
    simp only [eval1, Int.cast_mul, ih]
    ring

theorem eval1_mul (p q : Poly1) (x : ℝ) : eval1 (mul1 p q) x = eval1 p x * eval1 q x := by
  induction p with
  | nil => simp [mul1, eval1]
  | cons a ps ih => simp [mul1, eval1_add, eval1_scale, eval1, ih]; ring

theorem eval1_trim (p : Poly1) (x : ℝ) : eval1 (trim1 p) x = eval1 p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim1, eval1]
    cases h : trim1 cs with
    | nil =>
      rw [h] at ih
      simp only [eval1] at ih
      by_cases hc : c = 0
      · subst hc; simp [eval1, ← ih]
      · simp [hc, eval1, ← ih]
    | cons d ds =>
      rw [h] at ih
      simp [eval1, ← ih]

theorem eval2_add (p q : Poly2) (s x : ℝ) : eval2 (add2 p q) s x = eval2 p s x + eval2 q s x := by
  induction p generalizing q with
  | nil => simp [add2, eval2]
  | cons a ps ih =>
    cases q with
    | nil => simp [add2, eval2]
    | cons b qs => simp [add2, eval2, eval1_add, ih]; ring

theorem eval2_scale (c : ℤ) (p : Poly2) (s x : ℝ) :
    eval2 (scale2 c p) s x = (c : ℝ) * eval2 p s x := by
  induction p with
  | nil => simp [scale2, eval2]
  | cons r ps ih =>
    change eval2 (scale1 c r :: scale2 c ps) s x = (c : ℝ) * eval2 (r :: ps) s x
    simp only [eval2, eval1_scale, ih]
    ring

theorem eval2_map_mul1 (r : Poly1) (q : Poly2) (s x : ℝ) :
    eval2 (q.map (mul1 r)) s x = eval1 r x * eval2 q s x := by
  induction q with
  | nil => simp [eval2]
  | cons a qs ih => simp [eval2, eval1_mul, ih]; ring

theorem eval2_mul (p q : Poly2) (s x : ℝ) : eval2 (mul2 p q) s x = eval2 p s x * eval2 q s x := by
  induction p with
  | nil => simp [mul2, eval2]
  | cons r ps ih => simp [mul2, eval2_add, eval2_map_mul1, eval2, eval1, ih]; ring

theorem eval2_pow (p : Poly2) (n : ℕ) (s x : ℝ) : eval2 (pow2 p n) s x = (eval2 p s x) ^ n := by
  induction n with
  | zero => simp [pow2, eval2, eval1]
  | succ n ih => simp [pow2, eval2_mul, ih, pow_succ']

theorem eval2_trim (p : Poly2) (s x : ℝ) : eval2 (trim2 p) s x = eval2 p s x := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp only [trim2, eval2]
    cases h : trim2 rs with
    | nil =>
      rw [h] at ih
      simp only [eval2] at ih
      by_cases hr : (trim1 r).isEmpty
      · have hnil : trim1 r = [] := List.isEmpty_iff.mp hr
        have hr0 : eval1 r x = 0 := by rw [← eval1_trim, hnil]; rfl
        simp [hr, eval2, hr0, ← ih]
      · simp [hr, eval2, eval1_trim, ← ih]
    | cons d ds =>
      rw [h] at ih
      simp [eval2, eval1_trim, ← ih]

/-- Standard generators in `ℤ[s, x]`: `s`, `x`, `L0 + s`, and `y = L0 + s - x`. -/
def polyS : Poly2 := [[], [1]]
/-- Bernstein certificate definition: `polyX`. -/
def polyX : Poly2 := [[0, 1]]
/-- Bernstein certificate definition: `polyL`. -/
def polyL (L0 : ℕ) : Poly2 := [[(L0 : ℤ)], [1]]
/-- Bernstein certificate definition: `polyY`. -/
def polyY (L0 : ℕ) : Poly2 := [[(L0 : ℤ), -1], [1]]

theorem eval2_polyS (s x : ℝ) : eval2 polyS s x = s := by simp [polyS, eval2, eval1]
theorem eval2_polyX (s x : ℝ) : eval2 polyX s x = x := by simp [polyX, eval2, eval1]
theorem eval2_polyL (L0 : ℕ) (s x : ℝ) : eval2 (polyL L0) s x = (L0 : ℝ) + s := by
  simp [polyL, eval2, eval1]
theorem eval2_polyY (L0 : ℕ) (s x : ℝ) : eval2 (polyY L0) s x = (L0 : ℝ) + s - x := by
  simp [polyY, eval2, eval1]; ring

/-- Build a homogeneous Bernstein sum `∑ (r, j, c) ∈ terms, c * s^r * x^j * (L0 + s - x)^k`
where every coefficient `c : ℕ` is nonnegative. -/
def bernTerm (L0 r j k c : ℕ) : Poly2 :=
  scale2 (c : ℤ) (mul2 (pow2 polyS r) (mul2 (pow2 polyX j) (pow2 (polyY L0) k)))

/-- Bernstein certificate definition: `bernSum`. -/
def bernSum (L0 : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Poly2
  | [] => []
  | (r, j, k, c) :: ts => add2 (bernTerm L0 r j k c) (bernSum L0 ts)

theorem eval2_bernSum_nonneg (L0 : ℕ) (terms : List (ℕ × ℕ × ℕ × ℕ))
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ (L0 : ℝ) + s - x) :
    0 ≤ eval2 (bernSum L0 terms) s x := by
  induction terms with
  | nil => simp [bernSum, eval2]
  | cons t ts ih =>
    obtain ⟨r, j, k, c⟩ := t
    simp only [bernSum, bernTerm, eval2_add, eval2_scale, eval2_mul, eval2_pow,
      eval2_polyS, eval2_polyX, eval2_polyY]
    have h1 : 0 ≤ ((c : ℤ) : ℝ) * (s ^ r * (x ^ j * ((L0 : ℝ) + s - x) ^ k)) := by
      have hc : (0 : ℝ) ≤ ((c : ℤ) : ℝ) := by exact_mod_cast Nat.zero_le c
      positivity
    linarith

/-- Decidable certificate check for `target(s, x) ≥ 0` on `{s ≥ 0, 0 ≤ x ≤ L0 + s}` with `L0 > 0`.
-/
def checkBernStrip (L0 M den : ℕ) (target : Poly2) (terms : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (0 < L0) && (0 < den) &&
    (trim2 (mul2 (pow2 (polyL L0) M) (scale2 (den : ℤ) target)) == trim2 (bernSum L0 terms))

theorem eval2_nonneg_of_checkBernStrip {L0 M den : ℕ} {target : Poly2}
    {terms : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : checkBernStrip L0 M den target terms = true)
    {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ (L0 : ℝ) + s) :
    0 ≤ eval2 target s x := by
  simp only [checkBernStrip, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨hL0, hden⟩, heq⟩ := hok
  have heval : eval2 (mul2 (pow2 (polyL L0) M) (scale2 (den : ℤ) target)) s x =
      eval2 (bernSum L0 terms) s x := by
    rw [← eval2_trim, heq, eval2_trim]
  simp only [eval2_mul, eval2_pow, eval2_polyL, eval2_scale] at heval
  have hrhs : 0 ≤ eval2 (bernSum L0 terms) s x :=
    eval2_bernSum_nonneg L0 terms hs hx (sub_nonneg.mpr hxy)
  have hLpos : (0 : ℝ) < ((L0 : ℝ) + s) ^ M := by
    have : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hL0
    positivity
  have hdenpos : (0 : ℝ) < ((den : ℤ) : ℝ) := by exact_mod_cast hden
  have hprod : 0 ≤ ((L0 : ℝ) + s) ^ M * (((den : ℤ) : ℝ) * eval2 target s x) := by linarith
  have hfac : 0 < ((L0 : ℝ) + s) ^ M * ((den : ℤ) : ℝ) := mul_pos hLpos hdenpos
  have hrew : ((L0 : ℝ) + s) ^ M * (((den : ℤ) : ℝ) * eval2 target s x) =
      (((L0 : ℝ) + s) ^ M * ((den : ℤ) : ℝ)) * eval2 target s x := by ring
  rw [hrew] at hprod
  exact nonneg_of_mul_nonneg_right hprod hfac

/-- Decidable univariate check: all coefficients of `p(s)` are nonnegative integers. -/
def checkUnivarNonneg (p : Poly1) : Bool := p.all (fun c => decide (0 ≤ c))

theorem eval1_nonneg_of_checkUnivarNonneg {p : Poly1} (hok : checkUnivarNonneg p = true)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ eval1 p s := by
  induction p with
  | nil => simp [eval1]
  | cons c cs ih =>
    simp only [checkUnivarNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [eval1]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hok.1
    have hcs : 0 ≤ eval1 cs s := ih hok.2
    nlinarith

end APPTAllP

end

end Papers.appt_spectral_moments
