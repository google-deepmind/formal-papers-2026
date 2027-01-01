/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

namespace Papers.other_five_squarings

@[expose] public section

/-- Signed fixed-scale dyadic interval `[lo / D, hi / D]` with common scale `D > 0`. -/
structure DyadicIV where
  /-- Numerator of the lower endpoint at the common dyadic scale. -/
  lo : ℤ
  /-- Numerator of the upper endpoint at the common dyadic scale. -/
  hi : ℤ

namespace DyadicIV

/-- Real membership `lo ≤ D * x ≤ hi` (equivalently `lo / D ≤ x ≤ hi / D` when `0 < D`). -/
def Mem (D : ℤ) (u : DyadicIV) (x : ℝ) : Prop :=
  (u.lo : ℝ) ≤ (D : ℝ) * x ∧ (D : ℝ) * x ≤ (u.hi : ℝ)

/-- Exact integer embedding `n ↦ [n * D, n * D]` (matches `n << P` for `D = 2^P`). -/
def fromInt (D n : ℤ) : DyadicIV :=
  ⟨n * D, n * D⟩

/-- Interval negation `-[lo, hi] = [-hi, -lo]`. -/
def neg (u : DyadicIV) : DyadicIV :=
  ⟨-u.hi, -u.lo⟩

/-- Interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (u v : DyadicIV) : DyadicIV :=
  ⟨u.lo + v.lo, u.hi + v.hi⟩

/-- Interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (u v : DyadicIV) : DyadicIV :=
  ⟨u.lo - v.hi, u.hi - v.lo⟩

/-- Exact signed integer scaling of a dyadic interval. -/
def scaleInt (u : DyadicIV) (k : ℤ) : DyadicIV :=
  if 0 ≤ k then ⟨k * u.lo, k * u.hi⟩ else ⟨k * u.hi, k * u.lo⟩

/-- Outward-rounded interval multiplication at common scale `D`. -/
def mul (D : ℤ) (u v : DyadicIV) : DyadicIV :=
  let p1 := u.lo * v.lo
  let p2 := u.lo * v.hi
  let p3 := u.hi * v.lo
  let p4 := u.hi * v.hi
  let pmin := min (min (min p1 p2) p3) p4
  let pmax := max (max (max p1 p2) p3) p4
  ⟨Int.ediv pmin D, -((-pmax) / D)⟩

private theorem mul_ediv_le (n D : ℤ) (hD : 0 < D) : D * Int.ediv n D ≤ n := by
  have hdiv : D * (n / D) + n % D = n := Int.mul_ediv_add_emod n D
  have hmod : 0 ≤ n % D := @Int.emod_nonneg n D (ne_of_gt hD)
  change D * (n / D) ≤ n
  linarith

private theorem le_mul_cdiv (n D : ℤ) (hD : 0 < D) : n ≤ D * (-((-n) / D)) := by
  have h : D * ((-n) / D) ≤ -n := mul_ediv_le (-n) D hD
  rw [mul_neg]
  linarith

private theorem le_of_mul_le_mul_pos_left {a b c : ℝ} (ha : 0 < a) (h : a * b ≤ a * c) :
    b ≤ c := by
  cases lt_or_ge c b with
  | inl hcb =>
    have hpos : 0 < a * (b - c) := mul_pos ha (by linarith)
    rw [mul_sub] at hpos
    linarith
  | inr hbc => exact hbc

private theorem le_mul_of_endpoints {L t c d y : ℝ}
    (hcy : c ≤ y) (hyd : y ≤ d) (hc : L ≤ t * c) (hd : L ≤ t * d) :
    L ≤ t * y := by
  cases le_total 0 t with
  | inl ht => exact le_trans hc (mul_le_mul_of_nonneg_left hcy ht)
  | inr ht => exact le_trans hd (mul_le_mul_of_nonpos_left hyd ht)

private theorem le_mul_mul_of_endpoints {L a b c d x y : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d)
    (h1 : L ≤ a * c) (h2 : L ≤ a * d) (h3 : L ≤ b * c) (h4 : L ≤ b * d) :
    L ≤ x * y := by
  cases le_total 0 y with
  | inl hy =>
    exact le_trans (le_mul_of_endpoints hcy hyd h1 h2) (mul_le_mul_of_nonneg_right hax hy)
  | inr hy =>
    exact le_trans (le_mul_of_endpoints hcy hyd h3 h4) (mul_le_mul_of_nonpos_right hxb hy)

private theorem mul_le_of_endpoints {U t c d y : ℝ}
    (hcy : c ≤ y) (hyd : y ≤ d) (hc : t * c ≤ U) (hd : t * d ≤ U) :
    t * y ≤ U := by
  cases le_total 0 t with
  | inl ht => exact le_trans (mul_le_mul_of_nonneg_left hyd ht) hd
  | inr ht => exact le_trans (mul_le_mul_of_nonpos_left hcy ht) hc

private theorem mul_mul_le_of_endpoints {U a b c d x y : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d)
    (h1 : a * c ≤ U) (h2 : a * d ≤ U) (h3 : b * c ≤ U) (h4 : b * d ≤ U) :
    x * y ≤ U := by
  cases le_total 0 y with
  | inl hy =>
    exact le_trans (mul_le_mul_of_nonneg_right hxb hy) (mul_le_of_endpoints hcy hyd h3 h4)
  | inr hy =>
    exact le_trans (mul_le_mul_of_nonpos_right hax hy) (mul_le_of_endpoints hcy hyd h1 h2)

theorem lo_le_hi_of_mem (D : ℤ) (u : DyadicIV) (x : ℝ) (hu : Mem D u x) :
    u.lo ≤ u.hi := by
  have h : (u.lo : ℝ) ≤ (u.hi : ℝ) := le_trans hu.1 hu.2
  exact_mod_cast h

theorem mem_iff_div (D : ℤ) (hD : 0 < D) (u : DyadicIV) (x : ℝ) :
    Mem D u x ↔ (u.lo : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (u.hi : ℝ) / (D : ℝ) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [Mem, div_le_iff₀ hDr, le_div_iff₀ hDr, mul_comm x (D : ℝ)]

theorem fromInt_mem (D n : ℤ) : Mem D (fromInt D n) (n : ℝ) := by
  have h : ((n * D : ℤ) : ℝ) = (D : ℝ) * (n : ℝ) := by
    rw [Int.cast_mul, mul_comm]
  exact ⟨le_of_eq h, le_of_eq h.symm⟩

theorem neg_mem (D : ℤ) (u : DyadicIV) (x : ℝ) (hu : Mem D u x) :
    Mem D (neg u) (-x) := by
  constructor
  · change ((-u.hi : ℤ) : ℝ) ≤ (D : ℝ) * (-x)
    rw [Int.cast_neg, mul_neg]
    exact neg_le_neg hu.2
  · change (D : ℝ) * (-x) ≤ ((-u.lo : ℤ) : ℝ)
    rw [Int.cast_neg, mul_neg]
    exact neg_le_neg hu.1

theorem add_mem (D : ℤ) (u v : DyadicIV) (x y : ℝ)
    (hu : Mem D u x) (hv : Mem D v y) :
    Mem D (add u v) (x + y) := by
  constructor
  · change ((u.lo + v.lo : ℤ) : ℝ) ≤ (D : ℝ) * (x + y)
    rw [Int.cast_add, mul_add]
    exact add_le_add hu.1 hv.1
  · change (D : ℝ) * (x + y) ≤ ((u.hi + v.hi : ℤ) : ℝ)
    rw [Int.cast_add, mul_add]
    exact add_le_add hu.2 hv.2

theorem sub_mem (D : ℤ) (u v : DyadicIV) (x y : ℝ)
    (hu : Mem D u x) (hv : Mem D v y) :
    Mem D (sub u v) (x - y) := by
  constructor
  · change ((u.lo - v.hi : ℤ) : ℝ) ≤ (D : ℝ) * (x - y)
    rw [Int.cast_sub, mul_sub]
    exact sub_le_sub hu.1 hv.2
  · change (D : ℝ) * (x - y) ≤ ((u.hi - v.lo : ℤ) : ℝ)
    rw [Int.cast_sub, mul_sub]
    exact sub_le_sub hu.2 hv.1

theorem scaleInt_mem (D : ℤ) (u : DyadicIV) (k : ℤ) (x : ℝ) (hu : Mem D u x) :
    Mem D (scaleInt u k) ((k : ℝ) * x) := by
  have hcomm : (D : ℝ) * ((k : ℝ) * x) = (k : ℝ) * ((D : ℝ) * x) := by ring
  cases lt_or_ge k 0 with
  | inr hk =>
    have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdef : scaleInt u k = ⟨k * u.lo, k * u.hi⟩ := by
      unfold scaleInt
      exact ite_eq_left hk
    rw [hdef]
    constructor
    · change ((k * u.lo : ℤ) : ℝ) ≤ (D : ℝ) * ((k : ℝ) * x)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonneg_left hu.1 hkr
    · change (D : ℝ) * ((k : ℝ) * x) ≤ ((k * u.hi : ℤ) : ℝ)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonneg_left hu.2 hkr
  | inl hk =>
    have hnot : ¬ 0 ≤ k := fun h => by linarith
    have hk' : k ≤ 0 := le_of_lt hk
    have hkr : (k : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hk'
    have hdef : scaleInt u k = ⟨k * u.hi, k * u.lo⟩ := by
      unfold scaleInt
      exact ite_eq_right hnot
    rw [hdef]
    constructor
    · change ((k * u.hi : ℤ) : ℝ) ≤ (D : ℝ) * ((k : ℝ) * x)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonpos_left hu.2 hkr
    · change (D : ℝ) * ((k : ℝ) * x) ≤ ((k * u.lo : ℤ) : ℝ)
      rw [Int.cast_mul, hcomm]
      exact mul_le_mul_of_nonpos_left hu.1 hkr

theorem mul_mem (D : ℤ) (hD : 0 < D) (u v : DyadicIV) (x y : ℝ)
    (hu : Mem D u x) (hv : Mem D v y) :
    Mem D (mul D u v) (x * y) := by
  let p1 : ℤ := u.lo * v.lo
  let p2 : ℤ := u.lo * v.hi
  let p3 : ℤ := u.hi * v.lo
  let p4 : ℤ := u.hi * v.hi
  let pmin : ℤ := min (min (min p1 p2) p3) p4
  let pmax : ℤ := max (max (max p1 p2) p3) p4
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hxy : ((D : ℝ) * x) * ((D : ℝ) * y) = (D : ℝ) * ((D : ℝ) * (x * y)) := by ring
  constructor
  · change ((Int.ediv pmin D : ℤ) : ℝ) ≤ (D : ℝ) * (x * y)
    have hmin123 : pmin ≤ min (min p1 p2) p3 := min_le_left (min (min p1 p2) p3) p4
    have hmin12 : pmin ≤ min p1 p2 := le_trans hmin123 (min_le_left (min p1 p2) p3)
    have hp1 : pmin ≤ u.lo * v.lo := le_trans hmin12 (min_le_left p1 p2)
    have hp2 : pmin ≤ u.lo * v.hi := le_trans hmin12 (min_le_right p1 p2)
    have hp3 : pmin ≤ u.hi * v.lo := le_trans hmin123 (min_le_right (min p1 p2) p3)
    have hp4 : pmin ≤ u.hi * v.hi := min_le_right (min (min p1 p2) p3) p4
    have hlo_int : D * Int.ediv pmin D ≤ pmin := mul_ediv_le pmin D hD
    have hlo_real : (D : ℝ) * ((Int.ediv pmin D : ℤ) : ℝ) ≤ (pmin : ℝ) := by
      exact_mod_cast hlo_int
    have hprod : (pmin : ℝ) ≤ ((D : ℝ) * x) * ((D : ℝ) * y) :=
      le_mul_mul_of_endpoints hu.1 hu.2 hv.1 hv.2
        (by exact_mod_cast hp1) (by exact_mod_cast hp2)
        (by exact_mod_cast hp3) (by exact_mod_cast hp4)
    have hscaled : (D : ℝ) * ((Int.ediv pmin D : ℤ) : ℝ) ≤ (D : ℝ) * ((D : ℝ) * (x * y)) := by
      rw [← hxy]
      exact le_trans hlo_real hprod
    exact le_of_mul_le_mul_pos_left hDr hscaled
  · change (D : ℝ) * (x * y) ≤ ((-((-pmax) / D) : ℤ) : ℝ)
    have hmax123 : max (max p1 p2) p3 ≤ pmax := le_max_left (max (max p1 p2) p3) p4
    have hmax12 : max p1 p2 ≤ pmax := le_trans (le_max_left (max p1 p2) p3) hmax123
    have hp1 : u.lo * v.lo ≤ pmax := le_trans (le_max_left p1 p2) hmax12
    have hp2 : u.lo * v.hi ≤ pmax := le_trans (le_max_right p1 p2) hmax12
    have hp3 : u.hi * v.lo ≤ pmax := le_trans (le_max_right (max p1 p2) p3) hmax123
    have hp4 : u.hi * v.hi ≤ pmax := le_max_right (max (max p1 p2) p3) p4
    have hhi_int : pmax ≤ D * (-((-pmax) / D)) := le_mul_cdiv pmax D hD
    have hhi_real : (pmax : ℝ) ≤ (D : ℝ) * ((-((-pmax) / D) : ℤ) : ℝ) := by
      exact_mod_cast hhi_int
    have hprod : ((D : ℝ) * x) * ((D : ℝ) * y) ≤ (pmax : ℝ) :=
      mul_mul_le_of_endpoints hu.1 hu.2 hv.1 hv.2
        (by exact_mod_cast hp1) (by exact_mod_cast hp2)
        (by exact_mod_cast hp3) (by exact_mod_cast hp4)
    have hscaled : (D : ℝ) * ((D : ℝ) * (x * y)) ≤ (D : ℝ) * ((-((-pmax) / D) : ℤ) : ℝ) := by
      rw [← hxy]
      exact le_trans hprod hhi_real
    exact le_of_mul_le_mul_pos_left hDr hscaled

end DyadicIV



namespace DyadicCheb

/-- Explicit real recurrence for the Chebyshev value sequence used by the witness verifier.
Identification with the analytic Chebyshev polynomial is not proved or claimed here. -/
noncomputable def chebReal (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => (2 * x) * chebReal x (n + 1) - chebReal x n

/-- Explicit real recurrence for the first-derivative sequence used by the witness verifier.
Identification with the analytic derivative of `chebReal` is not proved or claimed here. -/
noncomputable def chebD1Real (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (2 * chebReal x (n + 1) + (2 * x) * chebD1Real x (n + 1)) - chebD1Real x n

/-- Explicit real recurrence for the second-derivative sequence used by the witness verifier.
Identification with the analytic second derivative of `chebReal` is not proved or claimed here. -/
noncomputable def chebD2Real (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (4 * chebD1Real x (n + 1) + (2 * x) * chebD2Real x (n + 1)) - chebD2Real x n

theorem chebReal_zero (x : ℝ) : chebReal x 0 = 1 := by
  conv_lhs => unfold chebReal


theorem chebReal_one (x : ℝ) : chebReal x 1 = x := by
  conv_lhs => unfold chebReal


theorem chebReal_succ_succ (x : ℝ) (n : ℕ) :
    chebReal x (n + 2) = (2 * x) * chebReal x (n + 1) - chebReal x n := by
  conv_lhs => unfold chebReal


theorem chebD1Real_zero (x : ℝ) : chebD1Real x 0 = 0 := by
  conv_lhs => unfold chebD1Real


theorem chebD1Real_one (x : ℝ) : chebD1Real x 1 = 1 := by
  conv_lhs => unfold chebD1Real


theorem chebD1Real_succ_succ (x : ℝ) (n : ℕ) :
    chebD1Real x (n + 2) =
      (2 * chebReal x (n + 1) + (2 * x) * chebD1Real x (n + 1)) - chebD1Real x n := by
  conv_lhs => unfold chebD1Real


theorem chebD2Real_zero (x : ℝ) : chebD2Real x 0 = 0 := by
  conv_lhs => unfold chebD2Real


theorem chebD2Real_one (x : ℝ) : chebD2Real x 1 = 0 := by
  conv_lhs => unfold chebD2Real


theorem chebD2Real_succ_succ (x : ℝ) (n : ℕ) :
    chebD2Real x (n + 2) =
      (4 * chebD1Real x (n + 1) + (2 * x) * chebD2Real x (n + 1)) - chebD2Real x n := by
  conv_lhs => unfold chebD2Real


/-- Six-component dyadic state `(T_n, T_{n+1}, T'_n, T'_{n+1}, T''_n, T''_{n+1})`
matching the loop variables in `cheb_odd_iv`. -/
structure ChebIVState where
  /-- Interval for the Chebyshev value of degree n. -/
  tPrev : DyadicIV
  /-- Interval for the Chebyshev value of degree n + 1. -/
  tCurr : DyadicIV
  /-- Interval for the first derivative at degree n. -/
  tpPrev : DyadicIV
  /-- Interval for the first derivative at degree n + 1. -/
  tpCurr : DyadicIV
  /-- Interval for the second derivative at degree n. -/
  tppPrev : DyadicIV
  /-- Interval for the second derivative at degree n + 1. -/
  tppCurr : DyadicIV

/-- One iteration of the outward-rounded recurrences in `cheb_odd_iv`,
preserving exact Python operation and evaluation order. -/
def chebStepIV (D : ℤ) (twoX : DyadicIV) (s : ChebIVState) : ChebIVState :=
  { tPrev := s.tCurr
    tCurr := DyadicIV.sub (DyadicIV.mul D twoX s.tCurr) s.tPrev
    tpPrev := s.tpCurr
    tpCurr :=
      DyadicIV.sub
        (DyadicIV.add (DyadicIV.scaleInt s.tCurr 2) (DyadicIV.mul D twoX s.tpCurr))
        s.tpPrev
    tppPrev := s.tppCurr
    tppCurr :=
      DyadicIV.sub
        (DyadicIV.add (DyadicIV.scaleInt s.tpCurr 4) (DyadicIV.mul D twoX s.tppCurr))
        s.tppPrev }

/-- `n` steps of `chebStepIV` with precomputed `twoX`, starting from the initial values
`(1, X, 0, 1, 0, 0)`. -/
def chebStateAuxIV (D : ℤ) (twoX X : DyadicIV) : ℕ → ChebIVState
  | 0 =>
    { tPrev := DyadicIV.fromInt D 1
      tCurr := X
      tpPrev := DyadicIV.fromInt D 0
      tpCurr := DyadicIV.fromInt D 1
      tppPrev := DyadicIV.fromInt D 0
      tppCurr := DyadicIV.fromInt D 0 }
  | n + 1 => chebStepIV D twoX (chebStateAuxIV D twoX X n)

/-- Dyadic recurrence state at step `n`, computing `twoX := DyadicIV.scaleInt X 2` once. -/
def chebStateIV (D : ℤ) (X : DyadicIV) (n : ℕ) : ChebIVState :=
  chebStateAuxIV D (DyadicIV.scaleInt X 2) X n

/-- Dyadic enclosure for `chebReal x n`. -/
def chebIV (D : ℤ) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  (chebStateIV D X n).tPrev

/-- Dyadic enclosure for `chebD1Real x n`. -/
def chebD1IV (D : ℤ) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  (chebStateIV D X n).tpPrev

/-- Dyadic enclosure for `chebD2Real x n`. -/
def chebD2IV (D : ℤ) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  (chebStateIV D X n).tppPrev

theorem chebIV_zero (D : ℤ) (X : DyadicIV) :
    chebIV D X 0 = DyadicIV.fromInt D 1 := rfl

theorem chebIV_one (D : ℤ) (X : DyadicIV) :
    chebIV D X 1 = X := rfl

theorem chebIV_succ_succ (D : ℤ) (X : DyadicIV) (n : ℕ) :
    chebIV D X (n + 2) =
      DyadicIV.sub
        (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebIV D X (n + 1)))
        (chebIV D X n) := rfl

theorem chebD1IV_zero (D : ℤ) (X : DyadicIV) :
    chebD1IV D X 0 = DyadicIV.fromInt D 0 := rfl

theorem chebD1IV_one (D : ℤ) (X : DyadicIV) :
    chebD1IV D X 1 = DyadicIV.fromInt D 1 := rfl

theorem chebD1IV_succ_succ (D : ℤ) (X : DyadicIV) (n : ℕ) :
    chebD1IV D X (n + 2) =
      DyadicIV.sub
        (DyadicIV.add
          (DyadicIV.scaleInt (chebIV D X (n + 1)) 2)
          (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebD1IV D X (n + 1))))
        (chebD1IV D X n) := rfl

theorem chebD2IV_zero (D : ℤ) (X : DyadicIV) :
    chebD2IV D X 0 = DyadicIV.fromInt D 0 := rfl

theorem chebD2IV_one (D : ℤ) (X : DyadicIV) :
    chebD2IV D X 1 = DyadicIV.fromInt D 0 := rfl

theorem chebD2IV_succ_succ (D : ℤ) (X : DyadicIV) (n : ℕ) :
    chebD2IV D X (n + 2) =
      DyadicIV.sub
        (DyadicIV.add
          (DyadicIV.scaleInt (chebD1IV D X (n + 1)) 4)
          (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebD2IV D X (n + 1))))
        (chebD2IV D X n) := rfl

theorem chebStateIV_tCurr_eq (D : ℤ) (X : DyadicIV) (n : ℕ) :
    (chebStateIV D X n).tCurr = chebIV D X (n + 1) := rfl

theorem chebStateIV_tpCurr_eq (D : ℤ) (X : DyadicIV) (n : ℕ) :
    (chebStateIV D X n).tpCurr = chebD1IV D X (n + 1) := rfl

theorem chebStateIV_tppCurr_eq (D : ℤ) (X : DyadicIV) (n : ℕ) :
    (chebStateIV D X n).tppCurr = chebD2IV D X (n + 1) := rfl

/-- Simultaneous induction proving enclosure for all six state components
(`n` and `n + 1` of the value, first-derivative, and second-derivative recurrences),
using only `0 < D` and `DyadicIV.Mem D X x`. -/
theorem chebStateIV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebStateIV D X n).tPrev (chebReal x n) ∧
    DyadicIV.Mem D (chebStateIV D X n).tCurr (chebReal x (n + 1)) ∧
    DyadicIV.Mem D (chebStateIV D X n).tpPrev (chebD1Real x n) ∧
    DyadicIV.Mem D (chebStateIV D X n).tpCurr (chebD1Real x (n + 1)) ∧
    DyadicIV.Mem D (chebStateIV D X n).tppPrev (chebD2Real x n) ∧
    DyadicIV.Mem D (chebStateIV D X n).tppCurr (chebD2Real x (n + 1)) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h1 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  have h4 : ((4 : ℤ) : ℝ) = 4 := by norm_num
  have h2X : DyadicIV.Mem D (DyadicIV.scaleInt X 2) (2 * x) := by
    have h := DyadicIV.scaleInt_mem D X 2 x hX
    rw [h2] at h
    exact h
  induction n with
  | zero =>
    have hT0 : DyadicIV.Mem D (DyadicIV.fromInt D 1) (chebReal x 0) := by
      rw [chebReal_zero]
      have h := DyadicIV.fromInt_mem D 1
      rw [h1] at h
      exact h
    have hT1 : DyadicIV.Mem D X (chebReal x 1) := by
      rw [chebReal_one]
      exact hX
    have hTp0 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (chebD1Real x 0) := by
      rw [chebD1Real_zero]
      have h := DyadicIV.fromInt_mem D 0
      rw [h0] at h
      exact h
    have hTp1 : DyadicIV.Mem D (DyadicIV.fromInt D 1) (chebD1Real x 1) := by
      rw [chebD1Real_one]
      have h := DyadicIV.fromInt_mem D 1
      rw [h1] at h
      exact h
    have hTpp0 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (chebD2Real x 0) := by
      rw [chebD2Real_zero]
      have h := DyadicIV.fromInt_mem D 0
      rw [h0] at h
      exact h
    have hTpp1 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (chebD2Real x 1) := by
      rw [chebD2Real_one]
      have h := DyadicIV.fromInt_mem D 0
      rw [h0] at h
      exact h
    exact ⟨hT0, hT1, hTp0, hTp1, hTpp0, hTpp1⟩
  | succ n ih =>
    have ⟨ht0, ht1, htp0, htp1, htpp0, htpp1⟩ := ih
    have ht2 :
        DyadicIV.Mem D
          (DyadicIV.sub
            (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebStateIV D X n).tCurr)
            (chebStateIV D X n).tPrev)
          (chebReal x (n + 2)) := by
      rw [chebReal_succ_succ]
      exact DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.mul_mem D hD _ _ _ _ h2X ht1)
        ht0
    have htp2 :
        DyadicIV.Mem D
          (DyadicIV.sub
            (DyadicIV.add
              (DyadicIV.scaleInt (chebStateIV D X n).tCurr 2)
              (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebStateIV D X n).tpCurr))
            (chebStateIV D X n).tpPrev)
          (chebD1Real x (n + 2)) := by
      rw [chebD1Real_succ_succ]
      have h2t :
          DyadicIV.Mem D (DyadicIV.scaleInt (chebStateIV D X n).tCurr 2)
            (2 * chebReal x (n + 1)) := by
        have h := DyadicIV.scaleInt_mem D (chebStateIV D X n).tCurr 2 (chebReal x (n + 1)) ht1
        rw [h2] at h
        exact h
      exact DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.add_mem D _ _ _ _ h2t (DyadicIV.mul_mem D hD _ _ _ _ h2X htp1))
        htp0
    have htpp2 :
        DyadicIV.Mem D
          (DyadicIV.sub
            (DyadicIV.add
              (DyadicIV.scaleInt (chebStateIV D X n).tpCurr 4)
              (DyadicIV.mul D (DyadicIV.scaleInt X 2) (chebStateIV D X n).tppCurr))
            (chebStateIV D X n).tppPrev)
          (chebD2Real x (n + 2)) := by
      rw [chebD2Real_succ_succ]
      have h4tp :
          DyadicIV.Mem D (DyadicIV.scaleInt (chebStateIV D X n).tpCurr 4)
            (4 * chebD1Real x (n + 1)) := by
        have h :=
          DyadicIV.scaleInt_mem D (chebStateIV D X n).tpCurr 4 (chebD1Real x (n + 1)) htp1
        rw [h4] at h
        exact h
      exact DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.add_mem D _ _ _ _ h4tp (DyadicIV.mul_mem D hD _ _ _ _ h2X htpp1))
        htpp0
    exact ⟨ht1, ht2, htp1, htp2, htpp1, htpp2⟩

/-- Simultaneous soundness of all three dyadic enclosures for any `n : ℕ`. -/
theorem chebIV_mem_all (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebIV D X n) (chebReal x n) ∧
    DyadicIV.Mem D (chebD1IV D X n) (chebD1Real x n) ∧
    DyadicIV.Mem D (chebD2IV D X n) (chebD2Real x n) := by
  have h := chebStateIV_mem D hD X x hX n
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

/-- Soundness of the Chebyshev value recurrence enclosure for any `n : ℕ`. -/
theorem chebIV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebIV D X n) (chebReal x n) :=
  (chebIV_mem_all D hD X x hX n).1

/-- Soundness of the first-derivative recurrence enclosure for any `n : ℕ`. -/
theorem chebD1IV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebD1IV D X n) (chebD1Real x n) :=
  (chebIV_mem_all D hD X x hX n).2.1

/-- Soundness of the second-derivative recurrence enclosure for any `n : ℕ`. -/
theorem chebD2IV_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (n : ℕ) :
    DyadicIV.Mem D (chebD2IV D X n) (chebD2Real x n) :=
  (chebIV_mem_all D hD X x hX n).2.2

/-- Soundness of all three dyadic enclosures at odd indices `2 * k + 1`,
corresponding to `T_odd[k]`, `Tp_odd[k]`, and `Tpp_odd[k]` in `cheb_odd_iv`. -/
theorem chebIV_odd_mem (D : ℤ) (hD : 0 < D) (X : DyadicIV) (x : ℝ)
    (hX : DyadicIV.Mem D X x) (k : ℕ) :
    DyadicIV.Mem D (chebIV D X (2 * k + 1)) (chebReal x (2 * k + 1)) ∧
    DyadicIV.Mem D (chebD1IV D X (2 * k + 1)) (chebD1Real x (2 * k + 1)) ∧
    DyadicIV.Mem D (chebD2IV D X (2 * k + 1)) (chebD2Real x (2 * k + 1)) :=
  chebIV_mem_all D hD X x hX (2 * k + 1)

end DyadicCheb



namespace DyadicChebSums

/-- Primitive-recursive real accumulator starting from `init` and adding `term k`
for `k = 0, ..., n - 1` in left-to-right loop order. -/
noncomputable def realSumFrom (init : ℝ) (term : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | n + 1 => realSumFrom init term n + term n

theorem realSumFrom_zero (init : ℝ) (term : ℕ → ℝ) :
    realSumFrom init term 0 = init := rfl

theorem realSumFrom_succ (init : ℝ) (term : ℕ → ℝ) (n : ℕ) :
    realSumFrom init term (n + 1) = realSumFrom init term n + term n := rfl

/-- Separating the initial real offset from the zero-initialized sum. -/
theorem realSumFrom_eq_add_zero (init : ℝ) (term : ℕ → ℝ) (n : ℕ) :
    realSumFrom init term n = init + realSumFrom 0 term n := by
  induction n with
  | zero =>
    rw [realSumFrom_zero, realSumFrom_zero]
    ring
  | succ n ih =>
    rw [realSumFrom_succ, realSumFrom_succ, ih]
    ring

/-- Congruence for `realSumFrom` on active indices `0 ≤ k < n`. -/
theorem realSumFrom_congr (init : ℝ) (term₁ term₂ : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, k < n → term₁ k = term₂ k) :
    realSumFrom init term₁ n = realSumFrom init term₂ n := by
  revert h
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    rw [realSumFrom_succ, realSumFrom_succ]
    rw [ih (fun k hk => h k (by omega))]
    rw [h n (by omega)]

/-- Primitive-recursive dyadic accumulator starting from the exact integer enclosure
`DyadicIV.fromInt D init` and adding `termIV k` for `k = 0, ..., n - 1`
in left-to-right loop order. -/
def ivSumFrom (D init : ℤ) (termIV : ℕ → DyadicIV) : ℕ → DyadicIV
  | 0 => DyadicIV.fromInt D init
  | n + 1 => DyadicIV.add (ivSumFrom D init termIV n) (termIV n)

theorem ivSumFrom_zero (D init : ℤ) (termIV : ℕ → DyadicIV) :
    ivSumFrom D init termIV 0 = DyadicIV.fromInt D init := rfl

theorem ivSumFrom_succ (D init : ℤ) (termIV : ℕ → DyadicIV) (n : ℕ) :
    ivSumFrom D init termIV (n + 1) =
      DyadicIV.add (ivSumFrom D init termIV n) (termIV n) := rfl

/-- Soundness of the primitive-recursive dyadic accumulator `ivSumFrom` using
`DyadicIV.fromInt_mem` and `DyadicIV.add_mem`. -/
theorem ivSumFrom_mem (D init : ℤ) (termIV : ℕ → DyadicIV) (term : ℕ → ℝ) (n : ℕ)
    (hterm : ∀ k, k < n → DyadicIV.Mem D (termIV k) (term k)) :
    DyadicIV.Mem D (ivSumFrom D init termIV n) (realSumFrom (init : ℝ) term n) := by
  revert hterm
  induction n with
  | zero =>
    intro _
    rw [ivSumFrom_zero, realSumFrom_zero]
    exact DyadicIV.fromInt_mem D init
  | succ n ih =>
    intro hterm
    rw [ivSumFrom_succ, realSumFrom_succ]
    exact DyadicIV.add_mem D _ _ _ _
      (ih (fun k hk => hterm k (by omega)))
      (hterm n (by omega))

/-- Coefficient-weighted real accumulator:
`weightedSumReal init c b n = init + ∑_{k=0}^{n-1} c k * b k`. -/
noncomputable def weightedSumReal (init : ℝ) (c b : ℕ → ℝ) (n : ℕ) : ℝ :=
  realSumFrom init (fun k => c k * b k) n

theorem weightedSumReal_zero (init : ℝ) (c b : ℕ → ℝ) :
    weightedSumReal init c b 0 = init := rfl

theorem weightedSumReal_succ (init : ℝ) (c b : ℕ → ℝ) (n : ℕ) :
    weightedSumReal init c b (n + 1) = weightedSumReal init c b n + c n * b n := rfl

/-- Coefficient-weighted dyadic accumulator starting from `DyadicIV.fromInt D init`
and adding `DyadicIV.mul D (C k) (B k)` for `k = 0, ..., n - 1` in left-to-right loop order. -/
def weightedSumIV (D init : ℤ) (C B : ℕ → DyadicIV) (n : ℕ) : DyadicIV :=
  ivSumFrom D init (fun k => DyadicIV.mul D (C k) (B k)) n

theorem weightedSumIV_zero (D init : ℤ) (C B : ℕ → DyadicIV) :
    weightedSumIV D init C B 0 = DyadicIV.fromInt D init := rfl

theorem weightedSumIV_succ (D init : ℤ) (C B : ℕ → DyadicIV) (n : ℕ) :
    weightedSumIV D init C B (n + 1) =
      DyadicIV.add (weightedSumIV D init C B n) (DyadicIV.mul D (C n) (B n)) := rfl

/-- Soundness of the coefficient-weighted dyadic accumulator `weightedSumIV`
using `ivSumFrom_mem` (`fromInt_mem`, `add_mem`) and `DyadicIV.mul_mem`. -/
theorem weightedSumIV_mem (D : ℤ) (hD : 0 < D) (init : ℤ)
    (C B : ℕ → DyadicIV) (c b : ℕ → ℝ) (n : ℕ)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k))
    (hB : ∀ k, k < n → DyadicIV.Mem D (B k) (b k)) :
    DyadicIV.Mem D (weightedSumIV D init C B n) (weightedSumReal (init : ℝ) c b n) := by
  exact ivSumFrom_mem D init
    (fun k => DyadicIV.mul D (C k) (B k))
    (fun k => c k * b k)
    n
    (fun k hk => DyadicIV.mul_mem D hD (C k) (B k) (c k) (b k) (hC k hk) (hB k hk))

/-- Real coefficient-weighted odd-Chebyshev value sum with negated integer target offset,
accumulated over `k = 0, ..., n - 1` using `DyadicCheb.chebReal`.
Identification with analytic Chebyshev polynomials is not proved or claimed here. -/
noncomputable def oddChebValReal (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedSumReal (-(target : ℝ)) c (fun k => DyadicCheb.chebReal x (2 * k + 1)) n

/-- Real coefficient-weighted odd-Chebyshev first-derivative sum starting from `0`,
accumulated over `k = 0, ..., n - 1` using `DyadicCheb.chebD1Real`.
No calculus identification with analytic derivatives is proved or claimed here. -/
noncomputable def oddChebD1Real (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedSumReal 0 c (fun k => DyadicCheb.chebD1Real x (2 * k + 1)) n

/-- Real coefficient-weighted odd-Chebyshev second-derivative sum starting from `0`,
accumulated over `k = 0, ..., n - 1` using `DyadicCheb.chebD2Real`.
No calculus identification with analytic second derivatives is proved or claimed here. -/
noncomputable def oddChebD2Real (c : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  weightedSumReal 0 c (fun k => DyadicCheb.chebD2Real x (2 * k + 1)) n

theorem oddChebValReal_zero (target : ℤ) (c : ℕ → ℝ) (x : ℝ) :
    oddChebValReal target c x 0 = -(target : ℝ) := rfl

theorem oddChebValReal_succ (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebValReal target c x (n + 1) =
      oddChebValReal target c x n + c n * DyadicCheb.chebReal x (2 * n + 1) := rfl

theorem oddChebValReal_eq_sub_target (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebValReal target c x n =
      weightedSumReal 0 c (fun k => DyadicCheb.chebReal x (2 * k + 1)) n - (target : ℝ) := by
  unfold oddChebValReal weightedSumReal
  rw [realSumFrom_eq_add_zero (-(target : ℝ))]
  ring

theorem oddChebD1Real_zero (c : ℕ → ℝ) (x : ℝ) :
    oddChebD1Real c x 0 = 0 := rfl

theorem oddChebD1Real_succ (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebD1Real c x (n + 1) =
      oddChebD1Real c x n + c n * DyadicCheb.chebD1Real x (2 * n + 1) := rfl

theorem oddChebD2Real_zero (c : ℕ → ℝ) (x : ℝ) :
    oddChebD2Real c x 0 = 0 := rfl

theorem oddChebD2Real_succ (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    oddChebD2Real c x (n + 1) =
      oddChebD2Real c x n + c n * DyadicCheb.chebD2Real x (2 * n + 1) := rfl

/-- Dyadic accumulator for the odd-Chebyshev value sum starting from
`DyadicIV.fromInt D (-target)`, matching `val` in `eval_F_iv` for `k = 0, ..., n - 1`. -/
def oddChebValIV (D target : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  weightedSumIV D (-target) C (fun k => DyadicCheb.chebIV D X (2 * k + 1)) n

/-- Dyadic accumulator for the odd-Chebyshev first-derivative sum starting from
`DyadicIV.fromInt D 0`, matching `der` in `eval_F_iv` and `eval_J_iv`
for `k = 0, ..., n - 1`. -/
def oddChebD1IV (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  weightedSumIV D 0 C (fun k => DyadicCheb.chebD1IV D X (2 * k + 1)) n

/-- Dyadic accumulator for the odd-Chebyshev second-derivative sum starting from
`DyadicIV.fromInt D 0`, matching `d2` in `eval_J_iv` for `k = 0, ..., n - 1`. -/
def oddChebD2IV (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) : DyadicIV :=
  weightedSumIV D 0 C (fun k => DyadicCheb.chebD2IV D X (2 * k + 1)) n

theorem oddChebValIV_zero (D target : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) :
    oddChebValIV D target C X 0 = DyadicIV.fromInt D (-target) := rfl

theorem oddChebValIV_succ (D target : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) :
    oddChebValIV D target C X (n + 1) =
      DyadicIV.add (oddChebValIV D target C X n)
        (DyadicIV.mul D (C n) (DyadicCheb.chebIV D X (2 * n + 1))) := rfl

theorem oddChebD1IV_zero (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) :
    oddChebD1IV D C X 0 = DyadicIV.fromInt D 0 := rfl

theorem oddChebD1IV_succ (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) :
    oddChebD1IV D C X (n + 1) =
      DyadicIV.add (oddChebD1IV D C X n)
        (DyadicIV.mul D (C n) (DyadicCheb.chebD1IV D X (2 * n + 1))) := rfl

theorem oddChebD2IV_zero (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) :
    oddChebD2IV D C X 0 = DyadicIV.fromInt D 0 := rfl

theorem oddChebD2IV_succ (D : ℤ) (C : ℕ → DyadicIV) (X : DyadicIV) (n : ℕ) :
    oddChebD2IV D C X (n + 1) =
      DyadicIV.add (oddChebD2IV D C X n)
        (DyadicIV.mul D (C n) (DyadicCheb.chebD2IV D X (2 * n + 1))) := rfl

/-- Soundness of the dyadic odd-Chebyshev value sum accumulator. -/
theorem oddChebValIV_mem (D : ℤ) (hD : 0 < D) (target : ℤ)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebValIV D target C X n) (oddChebValReal target c x n) := by
  have h := weightedSumIV_mem D hD (-target) C
    (fun k => DyadicCheb.chebIV D X (2 * k + 1))
    c
    (fun k => DyadicCheb.chebReal x (2 * k + 1))
    n hC
    (fun k _ => (DyadicCheb.chebIV_odd_mem D hD X x hX k).1)
  rw [Int.cast_neg] at h
  exact h

/-- Soundness of the dyadic odd-Chebyshev first-derivative sum accumulator. -/
theorem oddChebD1IV_mem (D : ℤ) (hD : 0 < D)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebD1IV D C X n) (oddChebD1Real c x n) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h := weightedSumIV_mem D hD 0 C
    (fun k => DyadicCheb.chebD1IV D X (2 * k + 1))
    c
    (fun k => DyadicCheb.chebD1Real x (2 * k + 1))
    n hC
    (fun k _ => (DyadicCheb.chebIV_odd_mem D hD X x hX k).2.1)
  rw [h0] at h
  exact h

/-- Soundness of the dyadic odd-Chebyshev second-derivative sum accumulator. -/
theorem oddChebD2IV_mem (D : ℤ) (hD : 0 < D)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebD2IV D C X n) (oddChebD2Real c x n) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h := weightedSumIV_mem D hD 0 C
    (fun k => DyadicCheb.chebD2IV D X (2 * k + 1))
    c
    (fun k => DyadicCheb.chebD2Real x (2 * k + 1))
    n hC
    (fun k _ => (DyadicCheb.chebIV_odd_mem D hD X x hX k).2.2)
  rw [h0] at h
  exact h

/-- Simultaneous soundness of all three coefficient-weighted odd-Chebyshev dyadic sums
(value with negated target offset, first derivative, and second derivative). -/
theorem oddChebSumsIV_mem_all (D : ℤ) (hD : 0 < D) (target : ℤ)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (X : DyadicIV) (x : ℝ) (n : ℕ)
    (hX : DyadicIV.Mem D X x)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (oddChebValIV D target C X n) (oddChebValReal target c x n) ∧
    DyadicIV.Mem D (oddChebD1IV D C X n) (oddChebD1Real c x n) ∧
    DyadicIV.Mem D (oddChebD2IV D C X n) (oddChebD2Real c x n) :=
  ⟨oddChebValIV_mem D hD target C c X x n hX hC,
   oddChebD1IV_mem D hD C c X x n hX hC,
   oddChebD2IV_mem D hD C c X x n hX hC⟩

/-- Real endpoint value sum at `x = 1` with negated integer target offset:
`-(target : ℝ) + ∑_{k=0}^{n-1} c k`. -/
noncomputable def endpointValReal (target : ℤ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  realSumFrom (-(target : ℝ)) c n

theorem endpointValReal_zero (target : ℤ) (c : ℕ → ℝ) :
    endpointValReal target c 0 = -(target : ℝ) := rfl

theorem endpointValReal_succ (target : ℤ) (c : ℕ → ℝ) (n : ℕ) :
    endpointValReal target c (n + 1) = endpointValReal target c n + c n := rfl

theorem endpointValReal_eq_sub_target (target : ℤ) (c : ℕ → ℝ) (n : ℕ) :
    endpointValReal target c n = realSumFrom 0 c n - (target : ℝ) := by
  unfold endpointValReal
  rw [realSumFrom_eq_add_zero (-(target : ℝ))]
  ring

/-- Dyadic accumulator for the separate endpoint sum at `x = 1`, starting from
`DyadicIV.fromInt D (-target)` and adding `C k` for `k = 0, ..., n - 1`,
matching `end_val` in `eval_F_iv`. -/
def endpointValIV (D target : ℤ) (C : ℕ → DyadicIV) (n : ℕ) : DyadicIV :=
  ivSumFrom D (-target) C n

theorem endpointValIV_zero (D target : ℤ) (C : ℕ → DyadicIV) :
    endpointValIV D target C 0 = DyadicIV.fromInt D (-target) := rfl

theorem endpointValIV_succ (D target : ℤ) (C : ℕ → DyadicIV) (n : ℕ) :
    endpointValIV D target C (n + 1) =
      DyadicIV.add (endpointValIV D target C n) (C n) := rfl

/-- Soundness of the separate endpoint dyadic sum `endpointValIV` with respect to
`endpointValReal`, using `DyadicIV.fromInt_mem` and `DyadicIV.add_mem`. -/
theorem endpointValIV_mem (D target : ℤ) (C : ℕ → DyadicIV) (c : ℕ → ℝ) (n : ℕ)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (endpointValIV D target C n) (endpointValReal target c n) := by
  have h := ivSumFrom_mem D (-target) C c n hC
  rw [Int.cast_neg] at h
  exact h

/-- Algebraic recurrence identity at `x = 1`: `chebReal 1 n = 1` for all `n : ℕ`.
Proved directly from the recurrence in `DyadicCheb` (no calculus). -/
theorem chebReal_at_one (n : ℕ) : DyadicCheb.chebReal 1 n = 1 := by
  have hpair : ∀ m : ℕ,
      DyadicCheb.chebReal 1 m = 1 ∧ DyadicCheb.chebReal 1 (m + 1) = 1 := by
    intro m
    induction m with
    | zero =>
      exact ⟨DyadicCheb.chebReal_zero 1, DyadicCheb.chebReal_one 1⟩
    | succ m ih =>
      have h2 : DyadicCheb.chebReal 1 (m + 2) = 1 := by
        rw [DyadicCheb.chebReal_succ_succ, ih.2, ih.1]
        ring
      exact ⟨ih.2, h2⟩
  exact (hpair n).1

/-- The endpoint sum `endpointValReal` equals the odd-Chebyshev value sum
`oddChebValReal` evaluated at `x = 1`. -/
theorem endpointValReal_eq_oddChebValReal_one (target : ℤ) (c : ℕ → ℝ) (n : ℕ) :
    endpointValReal target c n = oddChebValReal target c 1 n := by
  exact realSumFrom_congr (-(target : ℝ)) c
    (fun k => c k * DyadicCheb.chebReal 1 (2 * k + 1)) n
    (fun k _ => by
      rw [chebReal_at_one]
      ring)

/-- Soundness of the separate endpoint dyadic sum `endpointValIV` as an enclosure for
the odd-Chebyshev value sum evaluated at `x = 1`, matching `end_val` in `eval_F_iv`. -/
theorem endpointValIV_mem_oddChebValReal_one (D target : ℤ)
    (C : ℕ → DyadicIV) (c : ℕ → ℝ) (n : ℕ)
    (hC : ∀ k, k < n → DyadicIV.Mem D (C k) (c k)) :
    DyadicIV.Mem D (endpointValIV D target C n) (oddChebValReal target c 1 n) := by
  rw [← endpointValReal_eq_oddChebValReal_one]
  exact endpointValIV_mem D target C c n hC

end DyadicChebSums



namespace Paper46System

/-- Row index type for the 33-component contact system:
- `Sum.inl (Sum.inl i)` (`i : Fin 16`): contact value rows `0..15`,
- `Sum.inl (Sum.inr ())`: endpoint row `16` (`Q`),
- `Sum.inr i` (`i : Fin 16`): interior stationarity rows `17..32` (`Q + 1 + i`). -/
abbrev RowIdx : Type := (Fin 16 ⊕ Unit) ⊕ Fin 16

/-- Column / variable index type for the 33-variable contact system:
- `Sum.inl j` (`j : Fin 16`): interior abscissa variables `0..15`,
- `Sum.inr k` (`k : Fin 17`): odd-Chebyshev coefficient variables `16..32` (`Q + k`). -/
abbrev ColIdx : Type := Fin 16 ⊕ Fin 17

/-- Integer contact target for interior abscissa `i : Fin 16`:
`1` for even indices (`i.val % 2 = 0`) and `0` for odd indices. -/
def contactTarget (i : Fin 16) : ℤ :=
  if i.val % 2 = 0 then 1 else 0

/-- Integer target at the right endpoint `x = 1`. -/
def endpointTarget : ℤ := 1

private theorem dite_of_pos {p : Prop} [h : Decidable p] {α : Type}
    {t : p → α} {e : ¬ p → α} (hp : p) :
    dite p t e = t hp := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_of_pos {p : Prop} [h : Decidable p] {α : Type}
    {t e : α} (hp : p) :
    (if p then t else e) = t := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_of_neg {p : Prop} [h : Decidable p] {α : Type}
    {t e : α} (hnp : ¬ p) :
    (if p then t else e) = e := by
  cases h with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

private theorem mem_ite (p : Prop) [h : Decidable p] (D : ℤ)
    (u v : DyadicIV) (x y : ℝ)
    (ht : p → DyadicIV.Mem D u x)
    (hf : ¬ p → DyadicIV.Mem D v y) :
    DyadicIV.Mem D (if p then u else v) (if p then x else y) := by
  cases h with
  | isTrue hp => exact ht hp
  | isFalse hnp => exact hf hnp

private theorem fromInt_zero_mem (D : ℤ) :
    DyadicIV.Mem D (DyadicIV.fromInt D 0) (0 : ℝ) := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  have h := DyadicIV.fromInt_mem D 0
  rw [h0] at h
  exact h

private theorem fromInt_one_mem (D : ℤ) :
    DyadicIV.Mem D (DyadicIV.fromInt D 1) (1 : ℝ) := by
  have h1 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  have h := DyadicIV.fromInt_mem D 1
  rw [h1] at h
  exact h

theorem contactTarget_of_even (i : Fin 16) (h : i.val % 2 = 0) :
    contactTarget i = 1 := by
  unfold contactTarget
  exact ite_of_pos h

theorem contactTarget_of_odd (i : Fin 16) (h : i.val % 2 ≠ 0) :
    contactTarget i = 0 := by
  unfold contactTarget
  exact ite_of_neg h

/-- Total extension of the 17 real odd-Chebyshev coefficients to `ℕ → ℝ`,
padded by `0` outside `Fin 17`. -/
noncomputable def coeffRealExt (c : Fin 17 → ℝ) (k : ℕ) : ℝ :=
  if hk : k < 17 then c ⟨k, hk⟩ else 0

/-- Total extension of the 17 dyadic odd-Chebyshev coefficients to `ℕ → DyadicIV`,
padded by `DyadicIV.fromInt D 0` outside `Fin 17`. -/
def coeffIVExt (D : ℤ) (C : Fin 17 → DyadicIV) (k : ℕ) : DyadicIV :=
  if hk : k < 17 then C ⟨k, hk⟩ else DyadicIV.fromInt D 0

theorem coeffRealExt_of_lt (c : Fin 17 → ℝ) {k : ℕ} (hk : k < 17) :
    coeffRealExt c k = c ⟨k, hk⟩ := by
  unfold coeffRealExt
  exact dite_of_pos hk

theorem coeffIVExt_of_lt (D : ℤ) (C : Fin 17 → DyadicIV) {k : ℕ} (hk : k < 17) :
    coeffIVExt D C k = C ⟨k, hk⟩ := by
  unfold coeffIVExt
  exact dite_of_pos hk

theorem coeffIVExt_mem (D : ℤ) (C : Fin 17 → DyadicIV) (c : Fin 17 → ℝ)
    (hC : ∀ k : Fin 17, DyadicIV.Mem D (C k) (c k)) :
    ∀ k, k < 17 → DyadicIV.Mem D (coeffIVExt D C k) (coeffRealExt c k) := by
  intro k hk
  rw [coeffIVExt_of_lt D C hk, coeffRealExt_of_lt c hk]
  exact hC ⟨k, hk⟩

/-- Real residual vector of the contact system, defined explicitly via the recurrence-based
weighted sums in `DyadicChebSums`:
- contact values at `x i` with target `contactTarget i`,
- endpoint value at `1` with target `endpointTarget`,
- interior stationarity at `x i` via `oddChebD1Real`.
No identification with analytic Chebyshev polynomials or derivatives is claimed here. -/
noncomputable def residualReal (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (r : RowIdx) : ℝ :=
  match r with
  | Sum.inl (Sum.inl i) =>
      DyadicChebSums.oddChebValReal (contactTarget i) (coeffRealExt c) (x i) 17
  | Sum.inl (Sum.inr _) =>
      DyadicChebSums.oddChebValReal endpointTarget (coeffRealExt c) 1 17
  | Sum.inr i =>
      DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17

/-- Dyadic interval residual vector matching `eval_F_iv` operation-for-operation:
- contact values via `oddChebValIV`,
- endpoint value via the separate accumulator `endpointValIV`,
- interior stationarity via `oddChebD1IV`. -/
def residualIV (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (r : RowIdx) : DyadicIV :=
  match r with
  | Sum.inl (Sum.inl i) =>
      DyadicChebSums.oddChebValIV D (contactTarget i) (coeffIVExt D C) (X i) 17
  | Sum.inl (Sum.inr _) =>
      DyadicChebSums.endpointValIV D endpointTarget (coeffIVExt D C) 17
  | Sum.inr i =>
      DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17

theorem residualReal_contact (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (i : Fin 16) :
    residualReal x c (Sum.inl (Sum.inl i)) =
      DyadicChebSums.oddChebValReal (contactTarget i) (coeffRealExt c) (x i) 17 := rfl

theorem residualReal_endpoint (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (u : Unit) :
    residualReal x c (Sum.inl (Sum.inr u)) =
      DyadicChebSums.oddChebValReal endpointTarget (coeffRealExt c) 1 17 := rfl

theorem residualReal_stationarity (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (i : Fin 16) :
    residualReal x c (Sum.inr i) =
      DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17 := rfl

theorem residualReal_endpoint_eq_endpointValReal (x : Fin 16 → ℝ) (c : Fin 17 → ℝ) (u : Unit) :
    residualReal x c (Sum.inl (Sum.inr u)) =
      DyadicChebSums.endpointValReal endpointTarget (coeffRealExt c) 17 := by
  rw [residualReal_endpoint]
  exact (DyadicChebSums.endpointValReal_eq_oddChebValReal_one
    endpointTarget (coeffRealExt c) 17).symm

theorem residualIV_contact (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV) (i : Fin 16) :
    residualIV D X C (Sum.inl (Sum.inl i)) =
      DyadicChebSums.oddChebValIV D (contactTarget i) (coeffIVExt D C) (X i) 17 := rfl

theorem residualIV_endpoint (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV) (u : Unit) :
    residualIV D X C (Sum.inl (Sum.inr u)) =
      DyadicChebSums.endpointValIV D endpointTarget (coeffIVExt D C) 17 := rfl

theorem residualIV_stationarity (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i : Fin 16) :
    residualIV D X C (Sum.inr i) =
      DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17 := rfl

/-- Entrywise dyadic enclosure for every component of the residual vector under `0 < D`
and entrywise enclosure of all 16 abscissae and 17 coefficients. -/
theorem residualIV_mem (D : ℤ) (hD : 0 < D)
    (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (hX : ∀ i : Fin 16, DyadicIV.Mem D (X i) (x i))
    (hC : ∀ k : Fin 17, DyadicIV.Mem D (C k) (c k))
    (r : RowIdx) :
    DyadicIV.Mem D (residualIV D X C r) (residualReal x c r) := by
  have hCext : ∀ k, k < 17 → DyadicIV.Mem D (coeffIVExt D C k) (coeffRealExt c k) :=
    coeffIVExt_mem D C c hC
  cases r with
  | inl r1 =>
    cases r1 with
    | inl i =>
      rw [residualIV_contact, residualReal_contact]
      exact DyadicChebSums.oddChebValIV_mem D hD (contactTarget i)
        (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext
    | inr _ =>
      rw [residualIV_endpoint, residualReal_endpoint]
      exact DyadicChebSums.endpointValIV_mem_oddChebValReal_one D endpointTarget
        (coeffIVExt D C) (coeffRealExt c) 17 hCext
  | inr i =>
    rw [residualIV_stationarity, residualReal_stationarity]
    exact DyadicChebSums.oddChebD1IV_mem D hD
      (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext

/-- Real formal Jacobian entries of the contact system, defined explicitly via the recurrence
evaluations in `DyadicCheb` and weighted sums in `DyadicChebSums`.
Equality with an analytic Fréchet derivative of `residualReal` is neither assumed
nor proved here. -/
noncomputable def jacobianReal (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (r : RowIdx) (col : ColIdx) : ℝ :=
  match r, col with
  | Sum.inl (Sum.inl i), Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17 else 0
  | Sum.inl (Sum.inl i), Sum.inr k =>
      DyadicCheb.chebReal (x i) (2 * k.val + 1)
  | Sum.inl (Sum.inr _), Sum.inl _ =>
      0
  | Sum.inl (Sum.inr _), Sum.inr k =>
      DyadicCheb.chebReal 1 (2 * k.val + 1)
  | Sum.inr i, Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD2Real (coeffRealExt c) (x i) 17 else 0
  | Sum.inr i, Sum.inr k =>
      DyadicCheb.chebD1Real (x i) (2 * k.val + 1)

/-- Dyadic interval formal Jacobian entries matching `eval_J_iv` operation-for-operation. -/
def jacobianIV (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (r : RowIdx) (col : ColIdx) : DyadicIV :=
  match r, col with
  | Sum.inl (Sum.inl i), Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17 else DyadicIV.fromInt D 0
  | Sum.inl (Sum.inl i), Sum.inr k =>
      DyadicCheb.chebIV D (X i) (2 * k.val + 1)
  | Sum.inl (Sum.inr _), Sum.inl _ =>
      DyadicIV.fromInt D 0
  | Sum.inl (Sum.inr _), Sum.inr _ =>
      DyadicIV.fromInt D 1
  | Sum.inr i, Sum.inl j =>
      if i = j then DyadicChebSums.oddChebD2IV D (coeffIVExt D C) (X i) 17 else DyadicIV.fromInt D 0
  | Sum.inr i, Sum.inr k =>
      DyadicCheb.chebD1IV D (X i) (2 * k.val + 1)

theorem jacobianReal_contact_abscissa (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i j : Fin 16) :
    jacobianReal x c (Sum.inl (Sum.inl i)) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD1Real (coeffRealExt c) (x i) 17 else 0 := rfl

theorem jacobianReal_contact_coeff (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i : Fin 16) (k : Fin 17) :
    jacobianReal x c (Sum.inl (Sum.inl i)) (Sum.inr k) =
      DyadicCheb.chebReal (x i) (2 * k.val + 1) := rfl

theorem jacobianReal_endpoint_abscissa (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (u : Unit) (j : Fin 16) :
    jacobianReal x c (Sum.inl (Sum.inr u)) (Sum.inl j) = 0 := rfl

theorem jacobianReal_endpoint_coeff (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (u : Unit) (k : Fin 17) :
    jacobianReal x c (Sum.inl (Sum.inr u)) (Sum.inr k) =
      DyadicCheb.chebReal 1 (2 * k.val + 1) := rfl

theorem jacobianReal_endpoint_coeff_eq_one (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (u : Unit) (k : Fin 17) :
    jacobianReal x c (Sum.inl (Sum.inr u)) (Sum.inr k) = 1 := by
  rw [jacobianReal_endpoint_coeff]
  exact DyadicChebSums.chebReal_at_one (2 * k.val + 1)

theorem jacobianReal_stationarity_abscissa (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i j : Fin 16) :
    jacobianReal x c (Sum.inr i) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD2Real (coeffRealExt c) (x i) 17 else 0 := rfl

theorem jacobianReal_stationarity_coeff (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (i : Fin 16) (k : Fin 17) :
    jacobianReal x c (Sum.inr i) (Sum.inr k) =
      DyadicCheb.chebD1Real (x i) (2 * k.val + 1) := rfl

theorem jacobianIV_contact_abscissa (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i j : Fin 16) :
    jacobianIV D X C (Sum.inl (Sum.inl i)) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD1IV D (coeffIVExt D C) (X i) 17
      else DyadicIV.fromInt D 0 := rfl

theorem jacobianIV_contact_coeff (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i : Fin 16) (k : Fin 17) :
    jacobianIV D X C (Sum.inl (Sum.inl i)) (Sum.inr k) =
      DyadicCheb.chebIV D (X i) (2 * k.val + 1) := rfl

theorem jacobianIV_endpoint_abscissa (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (u : Unit) (j : Fin 16) :
    jacobianIV D X C (Sum.inl (Sum.inr u)) (Sum.inl j) = DyadicIV.fromInt D 0 := rfl

theorem jacobianIV_endpoint_coeff (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (u : Unit) (k : Fin 17) :
    jacobianIV D X C (Sum.inl (Sum.inr u)) (Sum.inr k) = DyadicIV.fromInt D 1 := rfl

theorem jacobianIV_stationarity_abscissa (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i j : Fin 16) :
    jacobianIV D X C (Sum.inr i) (Sum.inl j) =
      if i = j then DyadicChebSums.oddChebD2IV D (coeffIVExt D C) (X i) 17
      else DyadicIV.fromInt D 0 := rfl

theorem jacobianIV_stationarity_coeff (D : ℤ) (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (i : Fin 16) (k : Fin 17) :
    jacobianIV D X C (Sum.inr i) (Sum.inr k) =
      DyadicCheb.chebD1IV D (X i) (2 * k.val + 1) := rfl

/-- Entrywise dyadic enclosure for every entry of the formal Jacobian under `0 < D`
and entrywise enclosure of all 16 abscissae and 17 coefficients. -/
theorem jacobianIV_mem (D : ℤ) (hD : 0 < D)
    (X : Fin 16 → DyadicIV) (C : Fin 17 → DyadicIV)
    (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (hX : ∀ i : Fin 16, DyadicIV.Mem D (X i) (x i))
    (hC : ∀ k : Fin 17, DyadicIV.Mem D (C k) (c k))
    (r : RowIdx) (col : ColIdx) :
    DyadicIV.Mem D (jacobianIV D X C r col) (jacobianReal x c r col) := by
  have hCext : ∀ k, k < 17 → DyadicIV.Mem D (coeffIVExt D C k) (coeffRealExt c k) :=
    coeffIVExt_mem D C c hC
  cases r with
  | inl r1 =>
    cases r1 with
    | inl i =>
      cases col with
      | inl j =>
        rw [jacobianIV_contact_abscissa, jacobianReal_contact_abscissa]
        exact mem_ite (i = j) D _ _ _ _
          (fun _ => DyadicChebSums.oddChebD1IV_mem D hD
            (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext)
          (fun _ => fromInt_zero_mem D)
      | inr k =>
        rw [jacobianIV_contact_coeff, jacobianReal_contact_coeff]
        exact (DyadicCheb.chebIV_odd_mem D hD (X i) (x i) (hX i) k.val).1
    | inr _ =>
      cases col with
      | inl _ =>
        rw [jacobianIV_endpoint_abscissa, jacobianReal_endpoint_abscissa]
        exact fromInt_zero_mem D
      | inr k =>
        rw [jacobianIV_endpoint_coeff, jacobianReal_endpoint_coeff, DyadicChebSums.chebReal_at_one]
        exact fromInt_one_mem D
  | inr i =>
    cases col with
    | inl j =>
      rw [jacobianIV_stationarity_abscissa, jacobianReal_stationarity_abscissa]
      exact mem_ite (i = j) D _ _ _ _
        (fun _ => DyadicChebSums.oddChebD2IV_mem D hD
          (coeffIVExt D C) (coeffRealExt c) (X i) (x i) 17 (hX i) hCext)
        (fun _ => fromInt_zero_mem D)
    | inr k =>
      rw [jacobianIV_stationarity_coeff, jacobianReal_stationarity_coeff]
      exact (DyadicCheb.chebIV_odd_mem D hD (X i) (x i) (hX i) k.val).2.1

/-- Combined-vector real residual wrapper matching the single-vector `z` layout (`ColIdx → ℝ`). -/
noncomputable def evalFReal (z : ColIdx → ℝ) (r : RowIdx) : ℝ :=
  residualReal (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k)) r

/-- Combined-vector dyadic residual wrapper matching `eval_F_iv(z_iv)`. -/
def evalFIV (D : ℤ) (Z : ColIdx → DyadicIV) (r : RowIdx) : DyadicIV :=
  residualIV D (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k)) r

/-- Combined-vector real formal Jacobian wrapper matching the single-vector `z` layout.
Equality with an analytic derivative is neither assumed nor proved here. -/
noncomputable def evalJReal (z : ColIdx → ℝ) (r : RowIdx) (col : ColIdx) : ℝ :=
  jacobianReal (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k)) r col

/-- Combined-vector dyadic formal Jacobian wrapper matching `eval_J_iv(Z_iv)`. -/
def evalJIV (D : ℤ) (Z : ColIdx → DyadicIV) (r : RowIdx) (col : ColIdx) : DyadicIV :=
  jacobianIV D (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k)) r col

/-- Entrywise residual enclosure for the combined-vector interface `evalFIV` / `evalFReal`. -/
theorem evalFIV_mem (D : ℤ) (hD : 0 < D)
    (Z : ColIdx → DyadicIV) (z : ColIdx → ℝ)
    (hZ : ∀ col : ColIdx, DyadicIV.Mem D (Z col) (z col))
    (r : RowIdx) :
    DyadicIV.Mem D (evalFIV D Z r) (evalFReal z r) :=
  residualIV_mem D hD
    (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k))
    (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k))
    (fun i => hZ (Sum.inl i)) (fun k => hZ (Sum.inr k)) r

/-- Entrywise formal Jacobian enclosure for the combined-vector
interface `evalJIV` / `evalJReal`. -/
theorem evalJIV_mem (D : ℤ) (hD : 0 < D)
    (Z : ColIdx → DyadicIV) (z : ColIdx → ℝ)
    (hZ : ∀ col : ColIdx, DyadicIV.Mem D (Z col) (z col))
    (r : RowIdx) (col : ColIdx) :
    DyadicIV.Mem D (evalJIV D Z r col) (evalJReal z r col) :=
  jacobianIV_mem D hD
    (fun i => Z (Sum.inl i)) (fun k => Z (Sum.inr k))
    (fun i => z (Sum.inl i)) (fun k => z (Sum.inr k))
    (fun i => hZ (Sum.inl i)) (fun k => hZ (Sum.inr k)) r col

end Paper46System

end

end Papers.other_five_squarings
