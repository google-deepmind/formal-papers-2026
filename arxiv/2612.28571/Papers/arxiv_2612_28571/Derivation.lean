/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Asgharzadeh, Elham Mahdavi,
   "Eggert's formula", arXiv:2612.28571 (v1), https://arxiv.org/abs/2612.28571. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Lemma 1.2: iterated derivations in characteristic `p`

Let `D` be a derivation of a commutative ring `A` of prime characteristic `p` and let `u ∈ A`.

* `iterate_derivation_mul`: the iterated Leibniz rule `Dⁿ(ab) = ∑ᵢ C(n,i) Dⁱ(a) Dⁿ⁻ⁱ(b)`.
* `iterateDerivation`, `coe_iterateDerivation`: `Dᵖ` is again a derivation.
* `dagger`: the identity `(†)`, `D^{p-1}(u^{p-1} Du) = u^{p-1} Dᵖu - (Du)ᵖ`.
* `lemma_1_2`: Lemma 1.2, both claims together.

The proof of `(†)` differs from the multinomial count of the paper. Put `cⱼ = Dʲu / j!` for
`j < p` (the factorials are units in characteristic `p`) and `F = ∑_{j<p} cⱼ Xʲ`. By the
iterated Leibniz rule, `Dᵏ(uᵐ) = k! [Xᵏ] Fᵐ` for `k < p` (`iterate_pow_eq`). Wilson's theorem
then turns `(†)` into the identity `[X^{p-1}] (F^{p-1} F') = ([X¹] F)ᵖ`, which holds for every
polynomial over a ring of characteristic `p` (`coeff_pow_pred_mul_derivative`): over the
torsion-free universal coefficient ring, `p F^{p-1} F' = (Fᵖ)'`, and modulo `p` the coefficient
of `Xᵖ` in `Fᵖ` is `([X¹] F)ᵖ`.
-/

public section

namespace Papers.arxiv_2612_28571

open Finset Polynomial Nat

section Leibniz

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The iterated Leibniz rule `Dⁿ(ab) = ∑ᵢ C(n,i) Dⁱ(a) Dⁿ⁻ⁱ(b)`, used in the proof of
Lemma 1.2. -/
theorem iterate_derivation_mul (D : Derivation R A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ i ∈ range (n + 1), (n.choose i : A) * ((⇑D)^[i] a * (⇑D)^[n - i] b) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hD : D (a * b) = a * D b + D a * b := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
    rw [Function.iterate_succ_apply, hD, iterate_map_add, ih, ih,
      sum_choose_succ_mul (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have h : n - i + 1 = n + 1 - i := by omega
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, h]

/-- An iterate of a derivation is additive. -/
theorem iterate_derivation_add (D : Derivation R A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b :=
  iterate_map_add D n a b

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- In characteristic `p`, `Dᵖ(ab) = a Dᵖ(b) + Dᵖ(a) b`. -/
theorem iterate_prime_mul (D : Derivation R A A) (a b : A) :
    (⇑D)^[p] (a * b) = a * (⇑D)^[p] b + (⇑D)^[p] a * b := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have hmid : ∑ i ∈ range q, ((q + 1).choose (i + 1) : A) *
      ((⇑D)^[i + 1] a * (⇑D)^[q + 1 - (i + 1)] b) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    have hdvd : q + 1 ∣ (q + 1).choose (i + 1) :=
      hp.out.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
    rw [(CharP.cast_eq_zero_iff A (q + 1) _).mpr hdvd, zero_mul]
  rw [iterate_derivation_mul, sum_range_succ, sum_range_succ', hmid]
  simp [add_comm]

/-- `Dᵖ` as a derivation (the second claim of Lemma 1.2). -/
def iterateDerivation (D : Derivation R A A) : Derivation R A A :=
  Derivation.mk' ((D : A →ₗ[R] A) ^ p) fun a b => by
    rw [pow_apply_eq_iterate, pow_apply_eq_iterate, pow_apply_eq_iterate,
      Derivation.coeFn_coe, smul_eq_mul, smul_eq_mul, iterate_prime_mul p D, mul_comm b]

theorem coe_iterateDerivation (D : Derivation R A A) :
    ⇑(iterateDerivation p D) = (⇑D)^[p] := by
  ext a
  simp [iterateDerivation, pow_apply_eq_iterate]

end Leibniz

section Universal

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- Over a ring of characteristic `p`, `[X^{p-1}] (F^{p-1} F') = ([X¹] F)ᵖ` for every
polynomial `F`. -/
theorem coeff_pow_pred_mul_derivative (F : A[X]) :
    (F ^ (p - 1) * derivative F).coeff (p - 1) = F.coeff 1 ^ p := by
  set Fu : (MvPolynomial ℕ ℤ)[X] :=
    ∑ j ∈ range (F.natDegree + 1), C (MvPolynomial.X j) * X ^ j with hFu
  set ev : MvPolynomial ℕ ℤ →+* A :=
    MvPolynomial.eval₂Hom (Int.castRingHom A) fun j => F.coeff j with hev
  have hmap : Fu.map ev = F := by
    conv_rhs => rw [as_sum_range_C_mul_X_pow F]
    simp [hFu, hev, Polynomial.map_sum]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  have huniv : (Fu ^ (p - 1) * derivative Fu).coeff (p - 1) = (Fu ^ p).coeff p := by
    have h1 := congrArg (fun f : (MvPolynomial ℕ ℤ)[X] => f.coeff (p - 1)) (derivative_pow Fu p)
    simp only [coeff_derivative, mul_assoc, coeff_C_mul] at h1
    have hcast : ((↑(p - 1) : MvPolynomial ℕ ℤ) + 1) = (p : MvPolynomial ℕ ℤ) := by
      rw [← Nat.cast_add_one, hp1]
    rw [hp1, hcast, mul_comm] at h1
    have hpne : (p : MvPolynomial ℕ ℤ) ≠ 0 := by
      rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial ℕ ℤ)]
      exact (map_ne_zero_iff _ (MvPolynomial.C_injective ℕ ℤ)).mpr
        (by exact_mod_cast hp.out.ne_zero)
    exact (mul_left_cancel₀ hpne h1).symm
  have hfrob : (F ^ p).coeff p = F.coeff 1 ^ p := by
    have he := coeff_expand_mul' hp.out.pos F 1
    rw [mul_one] at he
    rw [← map_frobenius_expand p F, coeff_map, he, frobenius_def]
  rw [← hfrob, ← hmap, derivative_map, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map,
    huniv, ← coeff_map, Polynomial.map_pow]

end Universal

section Dagger

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- `(j!)⁻¹` in a ring of characteristic `p` (computed in `ZMod p`; meaningful for `j < p`). -/
noncomputable def invFact (j : ℕ) : A := ZMod.castHom (dvd_refl p) A ((j ! : ZMod p)⁻¹)

theorem factorial_mul_invFact {j : ℕ} (hj : j < p) : (j ! : A) * invFact (A := A) p j = 1 := by
  have h : (j ! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)
  rw [invFact, ← map_natCast (ZMod.castHom (dvd_refl p) A), ← map_mul, mul_inv_cancel₀ h,
    map_one]

/-- Wilson's theorem in a ring of characteristic `p`: `(p - 1)! = -1`. -/
theorem factorial_pred_cast : (((p - 1) ! : ℕ) : A) = -1 := by
  rw [← map_natCast (ZMod.castHom (dvd_refl p) A), ZMod.wilsons_lemma, map_neg, map_one]

/-- The coefficient `cⱼ = Dʲu / j!`. -/
noncomputable def egfCoeff (D : Derivation R A A) (u : A) (j : ℕ) : A :=
  invFact (A := A) p j * (⇑D)^[j] u

/-- The polynomial `F = ∑_{j<p} cⱼ Xʲ`. -/
noncomputable def egf (D : Derivation R A A) (u : A) : A[X] :=
  ∑ j ∈ range p, C (egfCoeff p D u j) * X ^ j

variable (D : Derivation R A A) (u : A)

theorem coeff_egf {k : ℕ} (hk : k < p) : (egf p D u).coeff k = egfCoeff p D u k := by
  simp [egf, hk]

theorem iterate_eq_factorial_mul {k : ℕ} (hk : k < p) :
    (⇑D)^[k] u = (k ! : A) * egfCoeff p D u k := by
  rw [egfCoeff, ← mul_assoc, factorial_mul_invFact p hk, one_mul]

/-- `Dᵏ(uᵐ) = k! [Xᵏ] Fᵐ` for `k < p`. -/
theorem iterate_pow_eq (m : ℕ) :
    ∀ k < p, (⇑D)^[k] (u ^ m) = (k ! : A) * (egf p D u ^ m).coeff k := by
  induction m with
  | zero =>
    intro k _
    rcases k with _ | k
    · simp
    · rw [pow_zero, pow_zero, Function.iterate_succ_apply, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero D), coeff_one]
      simp
  | succ m ih =>
    intro k hk
    rw [pow_succ, iterate_derivation_mul, pow_succ, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (egf p D u ^ m).coeff i * (egf p D u).coeff j), mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [ih i (by omega), iterate_eq_factorial_mul p D u (k := k - i) (by omega),
      coeff_egf p D u (k := k - i) (by omega)]
    have hc : ((k.choose i : ℕ) : A) * (i ! : A) * ((k - i) ! : A) = (k ! : A) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul,
        Nat.choose_mul_factorial_mul_factorial (n := k) (k := i) (by omega)]
    rw [← hc]
    ring

theorem egfCoeff_one : egfCoeff p D u 1 = D u := by
  have h := factorial_mul_invFact (A := A) p (j := 1) hp.out.one_lt
  rw [Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [egfCoeff, h, one_mul, Function.iterate_one]

/-- The combinatorial factor of the `i`-th middle term of `(†)`. -/
theorem choose_factorial_cast {q : ℕ} (hq : p = q + 1) {i : ℕ} (hi : i < q) :
    ((q.choose (i + 1) : ℕ) : A) * ((i + 1) ! : A) * ((q - i) ! : A) = (i : A) + 1 := by
  have hp0 : (q : A) + 1 = 0 := by
    have := CharP.cast_eq_zero A p
    rw [hq] at this
    exact_mod_cast this
  have hw : ((q ! : ℕ) : A) = -1 := by
    have := factorial_pred_cast (A := A) p
    rwa [hq, Nat.add_sub_cancel] at this
  have hfac : (q - i) ! = (q - i) * (q - (i + 1)) ! := by
    rw [show q - i = q - (i + 1) + 1 by omega, Nat.factorial_succ]
  have hc := Nat.choose_mul_factorial_mul_factorial (n := q) (k := i + 1) (by omega)
  have hsub : ((q - i : ℕ) : A) = (q : A) - i := by
    rw [Nat.cast_sub hi.le]
  calc ((q.choose (i + 1) : ℕ) : A) * ((i + 1) ! : A) * ((q - i) ! : A)
      = (((q.choose (i + 1) * (i + 1) ! * (q - (i + 1)) ! : ℕ) : A)) * ((q - i : ℕ) : A) := by
        rw [hfac]
        push_cast
        ring
    _ = (i : A) + 1 := by
        rw [hc, hw, hsub]
        linear_combination (-1 : A) * hp0

omit hp in
theorem natCast_add_one_eq_zero {q : ℕ} (hq : p = q + 1) : (q : A) + 1 = 0 := by
  have := CharP.cast_eq_zero A p
  rw [hq] at this
  exact_mod_cast this

/-- The terms of `[X^{p-1}] F^{p-1} F'` in terms of the coefficients of `F^{p-1}` and `F`. -/
theorem coeff_pow_mul_coeff_derivative {q : ℕ} (hq : p = q + 1) {i : ℕ} (hi : i < q) :
    (egf p D u ^ q).coeff (i + 1) * (derivative (egf p D u)).coeff (q - (i + 1)) =
      -(((i : A) + 1) * ((egf p D u ^ q).coeff (i + 1) * egfCoeff p D u (q - i))) := by
  rw [coeff_derivative, show q - (i + 1) + 1 = q - i by omega,
    coeff_egf p D u (k := q - i) (by omega), Nat.cast_sub (by omega : i + 1 ≤ q)]
  push_cast
  linear_combination ((egf p D u ^ q).coeff (i + 1) * egfCoeff p D u (q - i)) *
    natCast_add_one_eq_zero (A := A) p hq

/-- The identity `(†)` of Lemma 1.2: `D^{p-1}(u^{p-1} Du) = u^{p-1} Dᵖu - (Du)ᵖ`. -/
theorem dagger :
    (⇑D)^[p - 1] (u ^ (p - 1) * D u) = u ^ (p - 1) * (⇑D)^[p] u - D u ^ p := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have hq1 : p - 1 = q := by omega
  -- the middle terms of the Leibniz expansion
  have hmid : ∀ i ∈ range q, ((q.choose (i + 1) : ℕ) : A) *
      ((⇑D)^[i + 1] (u ^ q) * (⇑D)^[q - (i + 1)] (D u)) =
      ((i : A) + 1) * ((egf p D u ^ q).coeff (i + 1) * egfCoeff p D u (q - i)) := by
    intro i hi
    rw [mem_range] at hi
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      show q - (i + 1) + 1 = q - i by omega, iterate_pow_eq p D u q (i + 1) (by omega),
      iterate_eq_factorial_mul p D u (k := q - i) (by omega),
      ← choose_factorial_cast p hq hi]
    ring
  -- the coefficient identity for `F`
  have huniv := coeff_pow_pred_mul_derivative p (egf p D u)
  rw [hq1, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (egf p D u ^ q).coeff i * (derivative (egf p D u)).coeff j),
    sum_range_succ'] at huniv
  have hzero : (egf p D u ^ q).coeff 0 * (derivative (egf p D u)).coeff (q - 0) = 0 := by
    rw [coeff_derivative, Nat.sub_zero, natCast_add_one_eq_zero (A := A) p hq, mul_zero, mul_zero]
  rw [sum_congr rfl fun i hi => coeff_pow_mul_coeff_derivative p D u hq (mem_range.mp hi), hzero,
    add_zero, sum_neg_distrib, coeff_egf p D u hp.out.one_lt, egfCoeff_one,
    neg_eq_iff_eq_neg] at huniv
  rw [hq1, iterate_derivation_mul, sum_range_succ', sum_congr rfl hmid, huniv,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply, Nat.sub_zero,
    ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hq]
  ring

/-- **Lemma 1.2.** For a derivation `D` of a commutative ring of characteristic `p` and any `u`,
`(†)` `D^{p-1}(u^{p-1} Du) = u^{p-1} Dᵖu - (Du)ᵖ`; moreover `Dᵖ` is a derivation. -/
theorem lemma_1_2 :
    (⇑D)^[p - 1] (u ^ (p - 1) * D u) = u ^ (p - 1) * (⇑D)^[p] u - D u ^ p ∧
      ∃ D' : Derivation R A A, ⇑D' = (⇑D)^[p] :=
  ⟨dagger p D u, iterateDerivation p D, coe_iterateDerivation p D⟩

end Dagger

end Papers.arxiv_2612_28571
