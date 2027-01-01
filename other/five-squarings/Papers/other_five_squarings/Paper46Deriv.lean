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

public import Papers.other_five_squarings.Paper46System

namespace Papers.other_five_squarings

@[expose] public section

namespace Paper46Deriv

/-! ### Elementary `HasDerivAt` combinators on `ℝ` -/

/-- Transport `HasDerivAt` across an equality of derivative values. -/
theorem hasDerivAt_congr_deriv {f : ℝ → ℝ} {f₁' f₂' x : ℝ}
    (hf : HasDerivAt f f₁' x) (h : f₁' = f₂') :
    HasDerivAt f f₂' x := by
  rw [← h]
  exact hf

/-- Transport `HasDerivAt` across pointwise equality of functions on `ℝ`. -/
theorem hasDerivAt_congr_fun {f g : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ t, f t = g t) :
    HasDerivAt g f' x := by
  have hEq : f = g := funext hfg
  rw [← hEq]
  exact hf

/-- Constant real function derivative. -/
theorem hasDerivAt_const_real (c x : ℝ) :
    HasDerivAt (fun _ : ℝ => c) 0 x :=
  hasDerivAt_const _ _

/-- Identity real function derivative. -/
theorem hasDerivAt_id_real (x : ℝ) :
    HasDerivAt (fun t : ℝ => t) 1 x :=
  hasDerivAt_id x

/-- Sum rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_add_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x :=
  hf.add hg

/-- Difference rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_sub_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x :=
  hf.sub hg

/-- Product rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_mul_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  have h := hf.mul hg
  exact hasDerivAt_congr_deriv h (by ring)

/-- Constant left-scaling rule for real-valued functions on `ℝ`. -/
theorem hasDerivAt_const_mul_real (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  have hmul : HasDerivAt (fun t => c * f t) (0 * f x + c * f') x :=
    hasDerivAt_mul_real (hasDerivAt_const_real c x) hf
  exact hasDerivAt_congr_deriv hmul (by ring)

/-- Affine map derivative `d/ds (a + s * b) = b`. -/
theorem hasDerivAt_affine_real (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * b) b t := by
  have ha : HasDerivAt (fun _ : ℝ => a) 0 t := hasDerivAt_const_real a t
  have hs : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id_real t
  have hb : HasDerivAt (fun _ : ℝ => b) 0 t := hasDerivAt_const_real b t
  have hmul : HasDerivAt (fun s : ℝ => s * b) (1 * b + t * 0) t :=
    hasDerivAt_mul_real hs hb
  have hsb : HasDerivAt (fun s : ℝ => s * b) b t :=
    hasDerivAt_congr_deriv hmul (by ring)
  have hadd : HasDerivAt (fun s : ℝ => a + s * b) (0 + b) t :=
    hasDerivAt_add_real ha hsb
  exact hasDerivAt_congr_deriv hadd (by ring)

/-! ### Derivatives of `DyadicCheb.chebReal` and `DyadicCheb.chebD1Real` from their recurrences -/

/-- Simultaneous induction proving the chain-rule derivative of `chebReal (u s) n`
and `chebReal (u s) (n + 1)` directly from `chebReal` and `chebD1Real` recurrences. -/
theorem hasDerivAt_chebReal_comp_pair {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebReal (u s) n)
      (DyadicCheb.chebD1Real (u t) n * u') t ∧
    HasDerivAt (fun s => DyadicCheb.chebReal (u s) (n + 1))
      (DyadicCheb.chebD1Real (u t) (n + 1) * u') t := by
  induction n with
  | zero =>
    constructor
    · have h0 : HasDerivAt (fun s => DyadicCheb.chebReal (u s) 0)
          (DyadicCheb.chebD1Real (u t) 0 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun (hasDerivAt_const_real 1 t)
            (fun s => (DyadicCheb.chebReal_zero (u s)).symm))
          (by rw [DyadicCheb.chebD1Real_zero]; ring)
      exact h0
    · have h1 : HasDerivAt (fun s => DyadicCheb.chebReal (u s) 1)
          (DyadicCheb.chebD1Real (u t) 1 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun hu (fun s => (DyadicCheb.chebReal_one (u s)).symm))
          (by rw [DyadicCheb.chebD1Real_one]; ring)
      exact h1
  | succ n ih =>
    have ⟨h0, h1⟩ := ih
    have h2u : HasDerivAt (fun s => 2 * u s) (2 * u') t :=
      hasDerivAt_const_mul_real 2 hu
    have hprod :
        HasDerivAt (fun s => (2 * u s) * DyadicCheb.chebReal (u s) (n + 1))
          ((2 * u') * DyadicCheb.chebReal (u t) (n + 1) +
            (2 * u t) * (DyadicCheb.chebD1Real (u t) (n + 1) * u')) t :=
      hasDerivAt_mul_real h2u h1
    have hsub :
        HasDerivAt
          (fun s => (2 * u s) * DyadicCheb.chebReal (u s) (n + 1) - DyadicCheb.chebReal (u s) n)
          (((2 * u') * DyadicCheb.chebReal (u t) (n + 1) +
            (2 * u t) * (DyadicCheb.chebD1Real (u t) (n + 1) * u')) -
            DyadicCheb.chebD1Real (u t) n * u') t :=
      hasDerivAt_sub_real hprod h0
    have h2 :
        HasDerivAt (fun s => DyadicCheb.chebReal (u s) (n + 2))
          (DyadicCheb.chebD1Real (u t) (n + 2) * u') t := by
      have hfun :=
        hasDerivAt_congr_fun hsub (fun s => (DyadicCheb.chebReal_succ_succ (u s) n).symm)
      exact hasDerivAt_congr_deriv hfun (by rw [DyadicCheb.chebD1Real_succ_succ]; ring)
    exact ⟨h1, h2⟩

/-- Composable derivative of `s ↦ chebReal (u s) n` for any `HasDerivAt u u' t` and degree `n`. -/
theorem hasDerivAt_chebReal_comp {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebReal (u s) n)
      (DyadicCheb.chebD1Real (u t) n * u') t :=
  (hasDerivAt_chebReal_comp_pair hu n).1

/-- Exact derivative of `DyadicCheb.chebReal · n` equals `DyadicCheb.chebD1Real · n`
for every real argument `x` and degree `n`. -/
theorem hasDerivAt_chebReal (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicCheb.chebReal t n) (DyadicCheb.chebD1Real x n) x := by
  have h : HasDerivAt (fun t => DyadicCheb.chebReal t n) (DyadicCheb.chebD1Real x n * 1) x :=
    hasDerivAt_chebReal_comp (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-- Simultaneous induction proving the chain-rule derivative of `chebD1Real (u s) n`
and `chebD1Real (u s) (n + 1)` directly from `chebD1Real` and `chebD2Real` recurrences. -/
theorem hasDerivAt_chebD1Real_comp_pair {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) n)
      (DyadicCheb.chebD2Real (u t) n * u') t ∧
    HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) (n + 1))
      (DyadicCheb.chebD2Real (u t) (n + 1) * u') t := by
  induction n with
  | zero =>
    constructor
    · have h0 : HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) 0)
          (DyadicCheb.chebD2Real (u t) 0 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun (hasDerivAt_const_real 0 t)
            (fun s => (DyadicCheb.chebD1Real_zero (u s)).symm))
          (by rw [DyadicCheb.chebD2Real_zero]; ring)
      exact h0
    · have h1 : HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) 1)
          (DyadicCheb.chebD2Real (u t) 1 * u') t :=
        hasDerivAt_congr_deriv
          (hasDerivAt_congr_fun (hasDerivAt_const_real 1 t)
            (fun s => (DyadicCheb.chebD1Real_one (u s)).symm))
          (by rw [DyadicCheb.chebD2Real_one]; ring)
      exact h1
  | succ n ih =>
    have ⟨h0, h1⟩ := ih
    have ht1 :
        HasDerivAt (fun s => DyadicCheb.chebReal (u s) (n + 1))
          (DyadicCheb.chebD1Real (u t) (n + 1) * u') t :=
      hasDerivAt_chebReal_comp hu (n + 1)
    have h2t1 :
        HasDerivAt (fun s => 2 * DyadicCheb.chebReal (u s) (n + 1))
          (2 * (DyadicCheb.chebD1Real (u t) (n + 1) * u')) t :=
      hasDerivAt_const_mul_real 2 ht1
    have h2u : HasDerivAt (fun s => 2 * u s) (2 * u') t :=
      hasDerivAt_const_mul_real 2 hu
    have hprod :
        HasDerivAt (fun s => (2 * u s) * DyadicCheb.chebD1Real (u s) (n + 1))
          ((2 * u') * DyadicCheb.chebD1Real (u t) (n + 1) +
            (2 * u t) * (DyadicCheb.chebD2Real (u t) (n + 1) * u')) t :=
      hasDerivAt_mul_real h2u h1
    have hadd :
        HasDerivAt
          (fun s =>
            2 * DyadicCheb.chebReal (u s) (n + 1) +
              (2 * u s) * DyadicCheb.chebD1Real (u s) (n + 1))
          (2 * (DyadicCheb.chebD1Real (u t) (n + 1) * u') +
            ((2 * u') * DyadicCheb.chebD1Real (u t) (n + 1) +
              (2 * u t) * (DyadicCheb.chebD2Real (u t) (n + 1) * u'))) t :=
      hasDerivAt_add_real h2t1 hprod
    have hsub :
        HasDerivAt
          (fun s =>
            (2 * DyadicCheb.chebReal (u s) (n + 1) +
              (2 * u s) * DyadicCheb.chebD1Real (u s) (n + 1)) -
              DyadicCheb.chebD1Real (u s) n)
          ((2 * (DyadicCheb.chebD1Real (u t) (n + 1) * u') +
            ((2 * u') * DyadicCheb.chebD1Real (u t) (n + 1) +
              (2 * u t) * (DyadicCheb.chebD2Real (u t) (n + 1) * u'))) -
            DyadicCheb.chebD2Real (u t) n * u') t :=
      hasDerivAt_sub_real hadd h0
    have h2 :
        HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) (n + 2))
          (DyadicCheb.chebD2Real (u t) (n + 2) * u') t := by
      have hfun :=
        hasDerivAt_congr_fun hsub (fun s => (DyadicCheb.chebD1Real_succ_succ (u s) n).symm)
      exact hasDerivAt_congr_deriv hfun (by rw [DyadicCheb.chebD2Real_succ_succ]; ring)
    exact ⟨h1, h2⟩

/-- Composable derivative of `s ↦ chebD1Real (u s) n` for any `HasDerivAt u u' t` and degree `n`. -/
theorem hasDerivAt_chebD1Real_comp {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicCheb.chebD1Real (u s) n)
      (DyadicCheb.chebD2Real (u t) n * u') t :=
  (hasDerivAt_chebD1Real_comp_pair hu n).1

/-- Exact derivative of `DyadicCheb.chebD1Real · n` equals `DyadicCheb.chebD2Real · n`
for every real argument `x` and degree `n`. -/
theorem hasDerivAt_chebD1Real (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicCheb.chebD1Real t n) (DyadicCheb.chebD2Real x n) x := by
  have h : HasDerivAt (fun t => DyadicCheb.chebD1Real t n) (DyadicCheb.chebD2Real x n * 1) x :=
    hasDerivAt_chebD1Real_comp (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-! ### Accumulator and odd-Chebyshev sum derivatives -/

/-- Right-factoring a constant scalar out of a zero-initialized `realSumFrom`. -/
theorem realSumFrom_mul_right (term : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    DyadicChebSums.realSumFrom 0 (fun k => term k * a) n =
      DyadicChebSums.realSumFrom 0 term n * a := by
  induction n with
  | zero =>
    rw [DyadicChebSums.realSumFrom_zero, DyadicChebSums.realSumFrom_zero]
    ring
  | succ n ih =>
    rw [DyadicChebSums.realSumFrom_succ, DyadicChebSums.realSumFrom_succ, ih]
    ring

/-- Additivity of a zero-initialized `realSumFrom`. -/
theorem realSumFrom_add (term₁ term₂ : ℕ → ℝ) (n : ℕ) :
    DyadicChebSums.realSumFrom 0 (fun k => term₁ k + term₂ k) n =
      DyadicChebSums.realSumFrom 0 term₁ n + DyadicChebSums.realSumFrom 0 term₂ n := by
  induction n with
  | zero =>
    rw [DyadicChebSums.realSumFrom_zero, DyadicChebSums.realSumFrom_zero,
      DyadicChebSums.realSumFrom_zero]
    ring
  | succ n ih =>
    rw [DyadicChebSums.realSumFrom_succ, DyadicChebSums.realSumFrom_succ,
      DyadicChebSums.realSumFrom_succ, ih]
    ring

/-- A zero-initialized `realSumFrom` whose active summands vanish equals `0`. -/
theorem realSumFrom_zero_of_all_zero (term : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, k < n → term k = 0) :
    DyadicChebSums.realSumFrom 0 term n = 0 := by
  revert h
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    rw [DyadicChebSums.realSumFrom_succ, ih (fun k hk => h k (by omega)), h n (by omega)]
    ring

/-- Single-index selection for a zero-initialized `realSumFrom` without unfolding `n`. -/
theorem realSumFrom_single (k₀ : ℕ) (term : ℕ → ℝ) (n : ℕ) (hk₀ : k₀ < n) :
    DyadicChebSums.realSumFrom 0 (fun k => if k = k₀ then term k else 0) n = term k₀ := by
  revert hk₀
  induction n with
  | zero =>
    intro hk₀
    omega
  | succ n ih =>
    intro hk₀
    rw [DyadicChebSums.realSumFrom_succ]
    by_cases h : n = k₀
    · have hprev :
          DyadicChebSums.realSumFrom 0 (fun k => if k = k₀ then term k else 0) n = 0 :=
        realSumFrom_zero_of_all_zero _ n (fun k hk => by
          have hne : k ≠ k₀ := by omega
          exact ite_eq_right hne)
      rw [hprev, ite_eq_left h, h]
      ring
    · have hlt : k₀ < n := by omega
      rw [ih hlt, ite_eq_right h]
      ring

/-- Termwise differentiation of `DyadicChebSums.realSumFrom` by induction on `n`. -/
theorem hasDerivAt_realSumFrom (init : ℝ) (term : ℕ → ℝ → ℝ) (dterm : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (hterm : ∀ k, k < n → HasDerivAt (fun t => term k t) (dterm k) x) :
    HasDerivAt (fun t => DyadicChebSums.realSumFrom init (fun k => term k t) n)
      (DyadicChebSums.realSumFrom 0 dterm n) x := by
  revert hterm
  induction n with
  | zero =>
    intro _
    exact hasDerivAt_const_real init x
  | succ n ih =>
    intro hterm
    have hprev :
        HasDerivAt (fun t => DyadicChebSums.realSumFrom init (fun k => term k t) n)
          (DyadicChebSums.realSumFrom 0 dterm n) x :=
      ih (fun k hk => hterm k (by omega))
    have hlast : HasDerivAt (fun t => term n t) (dterm n) x :=
      hterm n (by omega)
    exact hasDerivAt_add_real hprev hlast

/-- Termwise differentiation of `DyadicChebSums.weightedSumReal` at fixed coefficients. -/
theorem hasDerivAt_weightedSumReal (init : ℝ) (c : ℕ → ℝ) (b : ℕ → ℝ → ℝ) (db : ℕ → ℝ)
    (x : ℝ) (n : ℕ)
    (hb : ∀ k, k < n → HasDerivAt (fun t => b k t) (db k) x) :
    HasDerivAt (fun t => DyadicChebSums.weightedSumReal init c (fun k => b k t) n)
      (DyadicChebSums.weightedSumReal 0 c db n) x :=
  hasDerivAt_realSumFrom init (fun k t => c k * b k t) (fun k => c k * db k) x n
    (fun k hk => hasDerivAt_const_mul_real (c k) (hb k hk))

/-- Product-rule differentiation of `DyadicChebSums.weightedSumReal` when both
coefficients and basis values depend differentiably on a scalar parameter. -/
theorem hasDerivAt_weightedSumReal_both (init : ℝ)
    (c : ℕ → ℝ → ℝ) (dc : ℕ → ℝ) (b : ℕ → ℝ → ℝ) (db : ℕ → ℝ)
    (t : ℝ) (n : ℕ)
    (hc : ∀ k, k < n → HasDerivAt (fun s => c k s) (dc k) t)
    (hb : ∀ k, k < n → HasDerivAt (fun s => b k s) (db k) t) :
    HasDerivAt
      (fun s => DyadicChebSums.weightedSumReal init (fun k => c k s) (fun k => b k s) n)
      (DyadicChebSums.weightedSumReal 0 dc (fun k => b k t) n +
        DyadicChebSums.weightedSumReal 0 (fun k => c k t) db n) t := by
  have h :=
    hasDerivAt_realSumFrom init
      (fun k s => c k s * b k s)
      (fun k => dc k * b k t + c k t * db k)
      t n
      (fun k hk => hasDerivAt_mul_real (hc k hk) (hb k hk))
  have hderiv :
      DyadicChebSums.realSumFrom 0 (fun k => dc k * b k t + c k t * db k) n =
      DyadicChebSums.weightedSumReal 0 dc (fun k => b k t) n +
        DyadicChebSums.weightedSumReal 0 (fun k => c k t) db n := by
    unfold DyadicChebSums.weightedSumReal
    exact realSumFrom_add (fun k => dc k * b k t) (fun k => c k t * db k) n
  exact hasDerivAt_congr_deriv h hderiv

/-- Composable derivative of `oddChebValReal` at fixed coefficients along a curve `u`. -/
theorem hasDerivAt_oddChebValReal_comp (target : ℤ) (c : ℕ → ℝ)
    {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicChebSums.oddChebValReal target c (u s) n)
      (DyadicChebSums.oddChebD1Real c (u t) n * u') t := by
  have h :=
    hasDerivAt_weightedSumReal (-(target : ℝ)) c
      (fun k s => DyadicCheb.chebReal (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u')
      t n
      (fun k _ => hasDerivAt_chebReal_comp hu (2 * k + 1))
  have hderiv :
      DyadicChebSums.weightedSumReal 0 c
        (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD1Real c (u t) n * u' := by
    unfold DyadicChebSums.oddChebD1Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right (fun k => c k * DyadicCheb.chebD1Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h hderiv

/-- Exact derivative of `DyadicChebSums.oddChebValReal` at fixed coefficients equals
`DyadicChebSums.oddChebD1Real` for every `target`, `c`, `x`, and `n`. -/
theorem hasDerivAt_oddChebValReal (target : ℤ) (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicChebSums.oddChebValReal target c t n)
      (DyadicChebSums.oddChebD1Real c x n) x := by
  have h :
      HasDerivAt (fun t => DyadicChebSums.oddChebValReal target c t n)
        (DyadicChebSums.oddChebD1Real c x n * 1) x :=
    hasDerivAt_oddChebValReal_comp target c (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-- Composable derivative of `oddChebD1Real` at fixed coefficients along a curve `u`. -/
theorem hasDerivAt_oddChebD1Real_comp (c : ℕ → ℝ)
    {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (n : ℕ) :
    HasDerivAt (fun s => DyadicChebSums.oddChebD1Real c (u s) n)
      (DyadicChebSums.oddChebD2Real c (u t) n * u') t := by
  have h :=
    hasDerivAt_weightedSumReal 0 c
      (fun k s => DyadicCheb.chebD1Real (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u')
      t n
      (fun k _ => hasDerivAt_chebD1Real_comp hu (2 * k + 1))
  have hderiv :
      DyadicChebSums.weightedSumReal 0 c
        (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD2Real c (u t) n * u' := by
    unfold DyadicChebSums.oddChebD2Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right (fun k => c k * DyadicCheb.chebD2Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h hderiv

/-- Exact derivative of `DyadicChebSums.oddChebD1Real` at fixed coefficients equals
`DyadicChebSums.oddChebD2Real` for every `c`, `x`, and `n`. -/
theorem hasDerivAt_oddChebD1Real (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => DyadicChebSums.oddChebD1Real c t n)
      (DyadicChebSums.oddChebD2Real c x n) x := by
  have h :
      HasDerivAt (fun t => DyadicChebSums.oddChebD1Real c t n)
        (DyadicChebSums.oddChebD2Real c x n * 1) x :=
    hasDerivAt_oddChebD1Real_comp c (hasDerivAt_id_real x) n
  exact hasDerivAt_congr_deriv h (by ring)

/-- Joint derivative of `oddChebValReal` when both coefficients and evaluation point vary. -/
theorem hasDerivAt_oddChebValReal_both (target : ℤ)
    (c : ℕ → ℝ → ℝ) (dc : ℕ → ℝ) {u : ℝ → ℝ} {u' t : ℝ} (n : ℕ)
    (hc : ∀ k, k < n → HasDerivAt (fun s => c k s) (dc k) t)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => DyadicChebSums.oddChebValReal target (fun k => c k s) (u s) n)
      (DyadicChebSums.weightedSumReal 0 dc
          (fun k => DyadicCheb.chebReal (u t) (2 * k + 1)) n +
        DyadicChebSums.oddChebD1Real (fun k => c k t) (u t) n * u') t := by
  have h :
      HasDerivAt (fun s => DyadicChebSums.oddChebValReal target (fun k => c k s) (u s) n)
        (DyadicChebSums.weightedSumReal 0 dc
            (fun k => DyadicCheb.chebReal (u t) (2 * k + 1)) n +
          DyadicChebSums.weightedSumReal 0 (fun k => c k t)
            (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u') n) t :=
    hasDerivAt_weightedSumReal_both (-(target : ℝ)) c dc
      (fun k s => DyadicCheb.chebReal (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u')
      t n hc (fun k _ => hasDerivAt_chebReal_comp hu (2 * k + 1))
  have hsecond :
      DyadicChebSums.weightedSumReal 0 (fun k => c k t)
        (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD1Real (fun k => c k t) (u t) n * u' := by
    unfold DyadicChebSums.oddChebD1Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right
      (fun k => c k t * DyadicCheb.chebD1Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h (by rw [hsecond])

/-- Joint derivative of `oddChebD1Real` when both coefficients and evaluation point vary. -/
theorem hasDerivAt_oddChebD1Real_both
    (c : ℕ → ℝ → ℝ) (dc : ℕ → ℝ) {u : ℝ → ℝ} {u' t : ℝ} (n : ℕ)
    (hc : ∀ k, k < n → HasDerivAt (fun s => c k s) (dc k) t)
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => DyadicChebSums.oddChebD1Real (fun k => c k s) (u s) n)
      (DyadicChebSums.weightedSumReal 0 dc
          (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1)) n +
        DyadicChebSums.oddChebD2Real (fun k => c k t) (u t) n * u') t := by
  have h :
      HasDerivAt (fun s => DyadicChebSums.oddChebD1Real (fun k => c k s) (u s) n)
        (DyadicChebSums.weightedSumReal 0 dc
            (fun k => DyadicCheb.chebD1Real (u t) (2 * k + 1)) n +
          DyadicChebSums.weightedSumReal 0 (fun k => c k t)
            (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u') n) t :=
    hasDerivAt_weightedSumReal_both 0 c dc
      (fun k s => DyadicCheb.chebD1Real (u s) (2 * k + 1))
      (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u')
      t n hc (fun k _ => hasDerivAt_chebD1Real_comp hu (2 * k + 1))
  have hsecond :
      DyadicChebSums.weightedSumReal 0 (fun k => c k t)
        (fun k => DyadicCheb.chebD2Real (u t) (2 * k + 1) * u') n =
      DyadicChebSums.oddChebD2Real (fun k => c k t) (u t) n * u' := by
    unfold DyadicChebSums.oddChebD2Real DyadicChebSums.weightedSumReal
    rw [← realSumFrom_mul_right
      (fun k => c k t * DyadicCheb.chebD2Real (u t) (2 * k + 1)) u' n]
    exact DyadicChebSums.realSumFrom_congr 0 _ _ n (fun k _ => by ring)
  exact hasDerivAt_congr_deriv h (by rw [hsecond])

/-! ### Directional and partial derivatives of `Paper46System.evalFReal`
vs `Paper46System.evalJReal` -/

/-- Standard basis direction in the 33-variable space `Paper46System.ColIdx → ℝ`. -/
noncomputable def basisDir (col₀ col : Paper46System.ColIdx) : ℝ :=
  if col = col₀ then 1 else 0

/-- Linear ray `t ↦ z + t • v` in `Paper46System.ColIdx → ℝ`. -/
noncomputable def rayVec (z v : Paper46System.ColIdx → ℝ) (t : ℝ)
    (col : Paper46System.ColIdx) : ℝ :=
  z col + t * v col

/-- Single-coordinate replacement `col₀ ↦ t` in `Paper46System.ColIdx → ℝ`. -/
def updateCol (z : Paper46System.ColIdx → ℝ) (col₀ : Paper46System.ColIdx) (t : ℝ)
    (col : Paper46System.ColIdx) : ℝ :=
  if col = col₀ then t else z col

/-- Row `r` of the formal Jacobian-vector product `evalJReal z · v`, summed over
the 16 abscissa columns and 17 coefficient columns via `DyadicChebSums.realSumFrom`. -/
noncomputable def jacobianVecProd (z v : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) : ℝ :=
  DyadicChebSums.realSumFrom 0
    (fun j =>
      if hj : j < 16 then
        Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) * v (Sum.inl ⟨j, hj⟩)
      else 0) 16 +
  DyadicChebSums.realSumFrom 0
    (fun k =>
      if hk : k < 17 then
        Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) * v (Sum.inr ⟨k, hk⟩)
      else 0) 17

theorem evalJReal_contact_abscissa (z : Paper46System.ColIdx → ℝ) (i j : Fin 16) :
    Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inl j) =
      if i = j then
        DyadicChebSums.oddChebD1Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17
      else 0 := rfl

theorem evalJReal_contact_coeff (z : Paper46System.ColIdx → ℝ) (i : Fin 16) (k : Fin 17) :
    Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inr k) =
      DyadicCheb.chebReal (z (Sum.inl i)) (2 * k.val + 1) := rfl

theorem evalJReal_endpoint_abscissa (z : Paper46System.ColIdx → ℝ) (u : Unit) (j : Fin 16) :
    Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inl j) = 0 := rfl

theorem evalJReal_endpoint_coeff (z : Paper46System.ColIdx → ℝ) (u : Unit) (k : Fin 17) :
    Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inr k) =
      DyadicCheb.chebReal 1 (2 * k.val + 1) := rfl

theorem evalJReal_stationarity_abscissa (z : Paper46System.ColIdx → ℝ) (i j : Fin 16) :
    Paper46System.evalJReal z (Sum.inr i) (Sum.inl j) =
      if i = j then
        DyadicChebSums.oddChebD2Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17
      else 0 := rfl

theorem evalJReal_stationarity_coeff (z : Paper46System.ColIdx → ℝ) (i : Fin 16) (k : Fin 17) :
    Paper46System.evalJReal z (Sum.inr i) (Sum.inr k) =
      DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k.val + 1) := rfl

theorem rayVec_zero (z v : Paper46System.ColIdx → ℝ) :
    rayVec z v 0 = z := by
  funext col
  unfold rayVec
  ring

theorem updateCol_self (z : Paper46System.ColIdx → ℝ) (col₀ : Paper46System.ColIdx) :
    updateCol z col₀ (z col₀) = z := by
  funext col
  unfold updateCol
  by_cases h : col = col₀
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

/-- Evaluating `jacobianVecProd` on a basis direction extracts the corresponding
column entry of `Paper46System.evalJReal` without unfolding `16` or `17`. -/
theorem jacobianVecProd_basisDir (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (col : Paper46System.ColIdx) :
    jacobianVecProd z (basisDir col) r = Paper46System.evalJReal z r col := by
  unfold jacobianVecProd
  cases col with
  | inl j₀ =>
    have h1 :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) *
                basisDir (Sum.inl j₀) (Sum.inl ⟨j, hj⟩)
            else 0) 16 =
        Paper46System.evalJReal z r (Sum.inl j₀) := by
      have hcongr :
          DyadicChebSums.realSumFrom 0
            (fun j =>
              if hj : j < 16 then
                Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) *
                  basisDir (Sum.inl j₀) (Sum.inl ⟨j, hj⟩)
              else 0) 16 =
          DyadicChebSums.realSumFrom 0
            (fun j =>
              if j = j₀.val then Paper46System.evalJReal z r (Sum.inl j₀) else 0) 16 := by
        apply DyadicChebSums.realSumFrom_congr
        intro j hj
        rw [dite_eq_left hj]
        unfold basisDir
        by_cases h : j = j₀.val
        · have heq : (⟨j, hj⟩ : Fin 16) = j₀ := Fin.ext h
          have hsum : (Sum.inl ⟨j, hj⟩ : Paper46System.ColIdx) = Sum.inl j₀ := by rw [heq]
          rw [ite_eq_left hsum, ite_eq_left h, heq]
          ring
        · have hne : (Sum.inl ⟨j, hj⟩ : Paper46System.ColIdx) ≠ Sum.inl j₀ := by
            intro hsum
            have hfin : (⟨j, hj⟩ : Fin 16) = j₀ := Sum.inl.inj hsum
            exact h (congrArg Fin.val hfin)
          rw [ite_eq_right hne, ite_eq_right h]
          ring
      rw [hcongr]
      exact realSumFrom_single j₀.val
        (fun _ => Paper46System.evalJReal z r (Sum.inl j₀)) 16 j₀.isLt
    have h2 :
        DyadicChebSums.realSumFrom 0
          (fun k =>
            if hk : k < 17 then
              Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) *
                basisDir (Sum.inl j₀) (Sum.inr ⟨k, hk⟩)
            else 0) 17 = 0 := by
      apply realSumFrom_zero_of_all_zero
      intro k hk
      rw [dite_eq_left hk]
      unfold basisDir
      have hne : (Sum.inr ⟨k, hk⟩ : Paper46System.ColIdx) ≠ Sum.inl j₀ := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      ring
    rw [h1, h2]
    ring
  | inr k₀ =>
    have h1 :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z r (Sum.inl ⟨j, hj⟩) *
                basisDir (Sum.inr k₀) (Sum.inl ⟨j, hj⟩)
            else 0) 16 = 0 := by
      apply realSumFrom_zero_of_all_zero
      intro j hj
      rw [dite_eq_left hj]
      unfold basisDir
      have hne : (Sum.inl ⟨j, hj⟩ : Paper46System.ColIdx) ≠ Sum.inr k₀ := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      ring
    have h2 :
        DyadicChebSums.realSumFrom 0
          (fun k =>
            if hk : k < 17 then
              Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) *
                basisDir (Sum.inr k₀) (Sum.inr ⟨k, hk⟩)
            else 0) 17 =
        Paper46System.evalJReal z r (Sum.inr k₀) := by
      have hcongr :
          DyadicChebSums.realSumFrom 0
            (fun k =>
              if hk : k < 17 then
                Paper46System.evalJReal z r (Sum.inr ⟨k, hk⟩) *
                  basisDir (Sum.inr k₀) (Sum.inr ⟨k, hk⟩)
              else 0) 17 =
          DyadicChebSums.realSumFrom 0
            (fun k =>
              if k = k₀.val then Paper46System.evalJReal z r (Sum.inr k₀) else 0) 17 := by
        apply DyadicChebSums.realSumFrom_congr
        intro k hk
        rw [dite_eq_left hk]
        unfold basisDir
        by_cases h : k = k₀.val
        · have heq : (⟨k, hk⟩ : Fin 17) = k₀ := Fin.ext h
          have hsum : (Sum.inr ⟨k, hk⟩ : Paper46System.ColIdx) = Sum.inr k₀ := by rw [heq]
          rw [ite_eq_left hsum, ite_eq_left h, heq]
          ring
        · have hne : (Sum.inr ⟨k, hk⟩ : Paper46System.ColIdx) ≠ Sum.inr k₀ := by
            intro hsum
            have hfin : (⟨k, hk⟩ : Fin 17) = k₀ := Sum.inr.inj hsum
            exact h (congrArg Fin.val hfin)
          rw [ite_eq_right hne, ite_eq_right h]
          ring
      rw [hcongr]
      exact realSumFrom_single k₀.val
        (fun _ => Paper46System.evalJReal z r (Sum.inr k₀)) 17 k₀.isLt
    rw [h1, h2]
    ring

/-- Simplified contact-row formula for `jacobianVecProd`. -/
theorem jacobianVecProd_contact (z v : Paper46System.ColIdx → ℝ) (i : Fin 16) :
    jacobianVecProd z v (Sum.inl (Sum.inl i)) =
      DyadicChebSums.oddChebD1Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i) +
        DyadicChebSums.weightedSumReal 0
          (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
          (fun k => DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1)) 17 := by
  unfold jacobianVecProd
  have h1 :
      DyadicChebSums.realSumFrom 0
        (fun j =>
          if hj : j < 16 then
            Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inl ⟨j, hj⟩) *
              v (Sum.inl ⟨j, hj⟩)
          else 0) 16 =
      DyadicChebSums.oddChebD1Real
        (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
        v (Sum.inl i) := by
    have hcongr :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inl ⟨j, hj⟩) *
                v (Sum.inl ⟨j, hj⟩)
            else 0) 16 =
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if j = i.val then
              DyadicChebSums.oddChebD1Real
                (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
                v (Sum.inl i)
            else 0) 16 := by
      apply DyadicChebSums.realSumFrom_congr
      intro j hj
      rw [dite_eq_left hj, evalJReal_contact_abscissa]
      by_cases h : j = i.val
      · have heq : i = ⟨j, hj⟩ := Fin.ext h.symm
        rw [ite_eq_left heq, ite_eq_left h, ← heq]
      · have hne : i ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq).symm
        rw [ite_eq_right hne, ite_eq_right h]
        ring
    rw [hcongr]
    exact realSumFrom_single i.val
      (fun _ =>
        DyadicChebSums.oddChebD1Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i)) 16 i.isLt
  have h2 :
      DyadicChebSums.realSumFrom 0
        (fun k =>
          if hk : k < 17 then
            Paper46System.evalJReal z (Sum.inl (Sum.inl i)) (Sum.inr ⟨k, hk⟩) *
              v (Sum.inr ⟨k, hk⟩)
          else 0) 17 =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1)) 17 := by
    unfold DyadicChebSums.weightedSumReal
    apply DyadicChebSums.realSumFrom_congr
    intro k hk
    rw [dite_eq_left hk, Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk,
      evalJReal_contact_coeff]
    change DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1) * v (Sum.inr ⟨k, hk⟩) =
      v (Sum.inr ⟨k, hk⟩) * DyadicCheb.chebReal (z (Sum.inl i)) (2 * k + 1)
    ring
  rw [h1, h2]

/-- Simplified endpoint-row formula for `jacobianVecProd`. -/
theorem jacobianVecProd_endpoint (z v : Paper46System.ColIdx → ℝ) (u : Unit) :
    jacobianVecProd z v (Sum.inl (Sum.inr u)) =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebReal 1 (2 * k + 1)) 17 := by
  unfold jacobianVecProd
  have h1 :
      DyadicChebSums.realSumFrom 0
        (fun j =>
          if hj : j < 16 then
            Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inl ⟨j, hj⟩) *
              v (Sum.inl ⟨j, hj⟩)
          else 0) 16 = 0 := by
    apply realSumFrom_zero_of_all_zero
    intro j hj
    rw [dite_eq_left hj, evalJReal_endpoint_abscissa]
    ring
  have h2 :
      DyadicChebSums.realSumFrom 0
        (fun k =>
          if hk : k < 17 then
            Paper46System.evalJReal z (Sum.inl (Sum.inr u)) (Sum.inr ⟨k, hk⟩) *
              v (Sum.inr ⟨k, hk⟩)
          else 0) 17 =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebReal 1 (2 * k + 1)) 17 := by
    unfold DyadicChebSums.weightedSumReal
    apply DyadicChebSums.realSumFrom_congr
    intro k hk
    rw [dite_eq_left hk, Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk,
      evalJReal_endpoint_coeff]
    change DyadicCheb.chebReal 1 (2 * k + 1) * v (Sum.inr ⟨k, hk⟩) =
      v (Sum.inr ⟨k, hk⟩) * DyadicCheb.chebReal 1 (2 * k + 1)
    ring
  rw [h1, h2]
  ring

/-- Simplified stationarity-row formula for `jacobianVecProd`. -/
theorem jacobianVecProd_stationarity (z v : Paper46System.ColIdx → ℝ) (i : Fin 16) :
    jacobianVecProd z v (Sum.inr i) =
      DyadicChebSums.oddChebD2Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i) +
        DyadicChebSums.weightedSumReal 0
          (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
          (fun k => DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1)) 17 := by
  unfold jacobianVecProd
  have h1 :
      DyadicChebSums.realSumFrom 0
        (fun j =>
          if hj : j < 16 then
            Paper46System.evalJReal z (Sum.inr i) (Sum.inl ⟨j, hj⟩) *
              v (Sum.inl ⟨j, hj⟩)
          else 0) 16 =
      DyadicChebSums.oddChebD2Real
        (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
        v (Sum.inl i) := by
    have hcongr :
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if hj : j < 16 then
              Paper46System.evalJReal z (Sum.inr i) (Sum.inl ⟨j, hj⟩) *
                v (Sum.inl ⟨j, hj⟩)
            else 0) 16 =
        DyadicChebSums.realSumFrom 0
          (fun j =>
            if j = i.val then
              DyadicChebSums.oddChebD2Real
                (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
                v (Sum.inl i)
            else 0) 16 := by
      apply DyadicChebSums.realSumFrom_congr
      intro j hj
      rw [dite_eq_left hj, evalJReal_stationarity_abscissa]
      by_cases h : j = i.val
      · have heq : i = ⟨j, hj⟩ := Fin.ext h.symm
        rw [ite_eq_left heq, ite_eq_left h, ← heq]
      · have hne : i ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq).symm
        rw [ite_eq_right hne, ite_eq_right h]
        ring
    rw [hcongr]
    exact realSumFrom_single i.val
      (fun _ =>
        DyadicChebSums.oddChebD2Real
          (Paper46System.coeffRealExt (fun k => z (Sum.inr k))) (z (Sum.inl i)) 17 *
          v (Sum.inl i)) 16 i.isLt
  have h2 :
      DyadicChebSums.realSumFrom 0
        (fun k =>
          if hk : k < 17 then
            Paper46System.evalJReal z (Sum.inr i) (Sum.inr ⟨k, hk⟩) *
              v (Sum.inr ⟨k, hk⟩)
          else 0) 17 =
      DyadicChebSums.weightedSumReal 0
        (Paper46System.coeffRealExt (fun k => v (Sum.inr k)))
        (fun k => DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1)) 17 := by
    unfold DyadicChebSums.weightedSumReal
    apply DyadicChebSums.realSumFrom_congr
    intro k hk
    rw [dite_eq_left hk, Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk,
      evalJReal_stationarity_coeff]
    change DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1) * v (Sum.inr ⟨k, hk⟩) =
      v (Sum.inr ⟨k, hk⟩) * DyadicCheb.chebD1Real (z (Sum.inl i)) (2 * k + 1)
    ring
  rw [h1, h2]

/-- Chain-rule derivative of `Paper46System.evalFReal` along any coordinatewise
differentiable curve `γ : ℝ → ColIdx → ℝ`, equal to the Jacobian-vector product
`jacobianVecProd (γ t) v r`. -/
theorem hasDerivAt_evalFReal_curve
    (γ : ℝ → Paper46System.ColIdx → ℝ) (v : Paper46System.ColIdx → ℝ)
    (t : ℝ) (r : Paper46System.RowIdx)
    (hγ : ∀ col : Paper46System.ColIdx, HasDerivAt (fun s => γ s col) (v col) t) :
    HasDerivAt (fun s => Paper46System.evalFReal (γ s) r)
      (jacobianVecProd (γ t) v r) t := by
  have hcoeff :
      ∀ k, k < 17 →
        HasDerivAt
          (fun s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (Paper46System.coeffRealExt (fun m => v (Sum.inr m)) k) t := by
    intro k hk
    have hbase : HasDerivAt (fun s => γ s (Sum.inr ⟨k, hk⟩)) (v (Sum.inr ⟨k, hk⟩)) t :=
      hγ (Sum.inr ⟨k, hk⟩)
    have hfun :
        HasDerivAt (fun s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (v (Sum.inr ⟨k, hk⟩)) t :=
      hasDerivAt_congr_fun hbase
        (fun s => (Paper46System.coeffRealExt_of_lt (fun m => γ s (Sum.inr m)) hk).symm)
    exact hasDerivAt_congr_deriv hfun
      (Paper46System.coeffRealExt_of_lt (fun m => v (Sum.inr m)) hk).symm
  cases r with
  | inl r1 =>
    cases r1 with
    | inl i =>
      have h :
          HasDerivAt (fun s => Paper46System.evalFReal (γ s) (Sum.inl (Sum.inl i)))
            (DyadicChebSums.weightedSumReal 0
                (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
                (fun k => DyadicCheb.chebReal (γ t (Sum.inl i)) (2 * k + 1)) 17 +
              DyadicChebSums.oddChebD1Real
                (Paper46System.coeffRealExt (fun m => γ t (Sum.inr m)))
                (γ t (Sum.inl i)) 17 * v (Sum.inl i)) t :=
        hasDerivAt_oddChebValReal_both (Paper46System.contactTarget i)
          (fun k s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
          17 hcoeff (hγ (Sum.inl i))
      exact hasDerivAt_congr_deriv h (by rw [jacobianVecProd_contact]; ring)
    | inr u =>
      have h :
          HasDerivAt (fun s => Paper46System.evalFReal (γ s) (Sum.inl (Sum.inr u)))
            (DyadicChebSums.weightedSumReal 0
                (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
                (fun k => DyadicCheb.chebReal 1 (2 * k + 1)) 17 +
              DyadicChebSums.oddChebD1Real
                (Paper46System.coeffRealExt (fun m => γ t (Sum.inr m)))
                1 17 * 0) t :=
        hasDerivAt_oddChebValReal_both Paper46System.endpointTarget
          (fun k s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
          (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
          17 hcoeff (hasDerivAt_const_real 1 t)
      exact hasDerivAt_congr_deriv h (by rw [jacobianVecProd_endpoint]; ring)
  | inr i =>
    have h :
        HasDerivAt (fun s => Paper46System.evalFReal (γ s) (Sum.inr i))
          (DyadicChebSums.weightedSumReal 0
              (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
              (fun k => DyadicCheb.chebD1Real (γ t (Sum.inl i)) (2 * k + 1)) 17 +
            DyadicChebSums.oddChebD2Real
              (Paper46System.coeffRealExt (fun m => γ t (Sum.inr m)))
              (γ t (Sum.inl i)) 17 * v (Sum.inl i)) t :=
      hasDerivAt_oddChebD1Real_both
        (fun k s => Paper46System.coeffRealExt (fun m => γ s (Sum.inr m)) k)
        (Paper46System.coeffRealExt (fun m => v (Sum.inr m)))
        17 hcoeff (hγ (Sum.inl i))
    exact hasDerivAt_congr_deriv h (by rw [jacobianVecProd_stationarity]; ring)

/-- Directional derivative of `Paper46System.evalFReal` at any parameter `t` along
the ray `s ↦ z + s • v`. -/
theorem hasDerivAt_evalFReal_ray_at (z v : Paper46System.ColIdx → ℝ)
    (t : ℝ) (r : Paper46System.RowIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z v s) r)
      (jacobianVecProd (rayVec z v t) v r) t :=
  hasDerivAt_evalFReal_curve (rayVec z v) v t r
    (fun col => hasDerivAt_affine_real (z col) (v col) t)

/-- Directional derivative of `Paper46System.evalFReal` at `t = 0` along any direction `v`. -/
theorem hasDerivAt_evalFReal_ray (z v : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z v s) r)
      (jacobianVecProd z v r) 0 :=
  hasDerivAt_congr_deriv
    (hasDerivAt_evalFReal_ray_at z v 0 r)
    (by rw [rayVec_zero])

/-- Directional derivative of `Paper46System.evalFReal` along any coordinate column
`col : ColIdx` equals the corresponding column entry `Paper46System.evalJReal z r col`. -/
theorem hasDerivAt_evalFReal_col_ray (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (col : Paper46System.ColIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z (basisDir col) s) r)
      (Paper46System.evalJReal z r col) 0 :=
  hasDerivAt_congr_deriv
    (hasDerivAt_evalFReal_ray z (basisDir col) r)
    (jacobianVecProd_basisDir z r col)

/-- Abscissa directional derivative of `Paper46System.evalFReal` along column `Sum.inl j`
equals the corresponding column entry `Paper46System.evalJReal z r (Sum.inl j)`. -/
theorem hasDerivAt_evalFReal_abscissa_ray (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (j : Fin 16) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z (basisDir (Sum.inl j)) s) r)
      (Paper46System.evalJReal z r (Sum.inl j)) 0 :=
  hasDerivAt_evalFReal_col_ray z r (Sum.inl j)

/-- Coefficient directional derivative of `Paper46System.evalFReal` along column `Sum.inr k`
equals the corresponding column entry `Paper46System.evalJReal z r (Sum.inr k)`. -/
theorem hasDerivAt_evalFReal_coeff_ray (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (k : Fin 17) :
    HasDerivAt (fun s => Paper46System.evalFReal (rayVec z (basisDir (Sum.inr k)) s) r)
      (Paper46System.evalJReal z r (Sum.inr k)) 0 :=
  hasDerivAt_evalFReal_col_ray z r (Sum.inr k)

/-- Coordinate partial derivative of `Paper46System.evalFReal` via single-column update
equals `Paper46System.evalJReal z r col₀`. -/
theorem hasDerivAt_evalFReal_updateCol (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (col₀ : Paper46System.ColIdx) :
    HasDerivAt (fun s => Paper46System.evalFReal (updateCol z col₀ s) r)
      (Paper46System.evalJReal z r col₀) (z col₀) := by
  have hγ :
      ∀ col : Paper46System.ColIdx,
        HasDerivAt (fun s => updateCol z col₀ s col) (basisDir col₀ col) (z col₀) := by
    intro col
    by_cases h : col = col₀
    · exact hasDerivAt_congr_deriv
        (hasDerivAt_congr_fun (hasDerivAt_id_real (z col₀))
          (fun s => by unfold updateCol; exact (ite_eq_left h).symm))
        (by unfold basisDir; exact (ite_eq_left h).symm)
    · exact hasDerivAt_congr_deriv
        (hasDerivAt_congr_fun (hasDerivAt_const_real (z col) (z col₀))
          (fun s => by unfold updateCol; exact (ite_eq_right h).symm))
        (by unfold basisDir; exact (ite_eq_right h).symm)
  have h := hasDerivAt_evalFReal_curve (updateCol z col₀) (basisDir col₀) (z col₀) r hγ
  exact hasDerivAt_congr_deriv h (by rw [updateCol_self, jacobianVecProd_basisDir])

/-- Abscissa coordinate partial derivative of `Paper46System.evalFReal`. -/
theorem hasDerivAt_evalFReal_abscissa_partial (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (j : Fin 16) :
    HasDerivAt (fun s => Paper46System.evalFReal (updateCol z (Sum.inl j) s) r)
      (Paper46System.evalJReal z r (Sum.inl j)) (z (Sum.inl j)) :=
  hasDerivAt_evalFReal_updateCol z r (Sum.inl j)

/-- Coefficient coordinate partial derivative of `Paper46System.evalFReal`. -/
theorem hasDerivAt_evalFReal_coeff_partial (z : Paper46System.ColIdx → ℝ)
    (r : Paper46System.RowIdx) (k : Fin 17) :
    HasDerivAt (fun s => Paper46System.evalFReal (updateCol z (Sum.inr k) s) r)
      (Paper46System.evalJReal z r (Sum.inr k)) (z (Sum.inr k)) :=
  hasDerivAt_evalFReal_updateCol z r (Sum.inr k)

/-- Split `(x, c)` abscissa directional derivative of `Paper46System.residualReal`
equals the abscissa column of `Paper46System.jacobianReal`. -/
theorem hasDerivAt_residualReal_abscissa_ray (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (r : Paper46System.RowIdx) (j : Fin 16) :
    HasDerivAt
      (fun t => Paper46System.residualReal (fun i => if i = j then x i + t else x i) c r)
      (Paper46System.jacobianReal x c r (Sum.inl j)) 0 := by
  let z : Paper46System.ColIdx → ℝ := fun col =>
    match col with
    | Sum.inl i => x i
    | Sum.inr k => c k
  have h := hasDerivAt_evalFReal_abscissa_ray z r j
  have hfun :
      ∀ t : ℝ,
        Paper46System.evalFReal (rayVec z (basisDir (Sum.inl j)) t) r =
          Paper46System.residualReal (fun i => if i = j then x i + t else x i) c r := by
    intro t
    unfold Paper46System.evalFReal
    have hx :
        (fun i => rayVec z (basisDir (Sum.inl j)) t (Sum.inl i)) =
          (fun i => if i = j then x i + t else x i) := by
      funext i
      unfold rayVec basisDir
      by_cases hij : i = j
      · have hsum : (Sum.inl i : Paper46System.ColIdx) = Sum.inl j := by rw [hij]
        rw [ite_eq_left hsum, ite_eq_left hij]
        change x i + t * 1 = x i + t
        ring
      · have hne : (Sum.inl i : Paper46System.ColIdx) ≠ Sum.inl j :=
          fun hsum => hij (Sum.inl.inj hsum)
        rw [ite_eq_right hne, ite_eq_right hij]
        change x i + t * 0 = x i
        ring
    have hc :
        (fun k => rayVec z (basisDir (Sum.inl j)) t (Sum.inr k)) = c := by
      funext k
      unfold rayVec basisDir
      have hne : (Sum.inr k : Paper46System.ColIdx) ≠ Sum.inl j := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      change c k + t * 0 = c k
      ring
    rw [hx, hc]
  exact hasDerivAt_congr_fun h hfun

/-- Split `(x, c)` coefficient directional derivative of `Paper46System.residualReal`
equals the coefficient column of `Paper46System.jacobianReal`. -/
theorem hasDerivAt_residualReal_coeff_ray (x : Fin 16 → ℝ) (c : Fin 17 → ℝ)
    (r : Paper46System.RowIdx) (k₀ : Fin 17) :
    HasDerivAt
      (fun t => Paper46System.residualReal x (fun k => if k = k₀ then c k + t else c k) r)
      (Paper46System.jacobianReal x c r (Sum.inr k₀)) 0 := by
  let z : Paper46System.ColIdx → ℝ := fun col =>
    match col with
    | Sum.inl i => x i
    | Sum.inr k => c k
  have h := hasDerivAt_evalFReal_coeff_ray z r k₀
  have hfun :
      ∀ t : ℝ,
        Paper46System.evalFReal (rayVec z (basisDir (Sum.inr k₀)) t) r =
          Paper46System.residualReal x (fun k => if k = k₀ then c k + t else c k) r := by
    intro t
    unfold Paper46System.evalFReal
    have hx :
        (fun i => rayVec z (basisDir (Sum.inr k₀)) t (Sum.inl i)) = x := by
      funext i
      unfold rayVec basisDir
      have hne : (Sum.inl i : Paper46System.ColIdx) ≠ Sum.inr k₀ := by
        intro hsum
        cases hsum
      rw [ite_eq_right hne]
      change x i + t * 0 = x i
      ring
    have hc :
        (fun k => rayVec z (basisDir (Sum.inr k₀)) t (Sum.inr k)) =
          (fun k => if k = k₀ then c k + t else c k) := by
      funext k
      unfold rayVec basisDir
      by_cases hkk : k = k₀
      · have hsum : (Sum.inr k : Paper46System.ColIdx) = Sum.inr k₀ := by rw [hkk]
        rw [ite_eq_left hsum, ite_eq_left hkk]
        change c k + t * 1 = c k + t
        ring
      · have hne : (Sum.inr k : Paper46System.ColIdx) ≠ Sum.inr k₀ :=
          fun hsum => hkk (Sum.inr.inj hsum)
        rw [ite_eq_right hne, ite_eq_right hkk]
        change c k + t * 0 = c k
        ring
    rw [hx, hc]
  exact hasDerivAt_congr_fun h hfun

end Paper46Deriv

end

end Papers.other_five_squarings
