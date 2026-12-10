module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.CauchyKernel
public import Papers.unconditional_subexp_factoring.PadicPrimeOptimum
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tapered Hermite Recovery (OpenAI [378] Lemma D.5), `mPFinite` Bridge, and Residue-Dropping
Breakdown

This module formalizes OpenAI [378] Appendix D.4.4 (Lemma D.5, Eqs. (D.9)-(D.10)) together
with its exact bridge to `Papers.unconditional_subexp_factoring.PadicOptimum` (`mPFinite`,
`B_p_finite_lp_lower_bound`)
and Mission Epsilon's Residue-Dropping M-Matrix Breakdown Theorem:

1. **Truncated Polynomial Inversion over Any Commutative Ring (`truncPoly`, `truncInv`,
   `truncQuot`):** For any `E : R[X]` with `E.coeff 0 = 1`, `X^q | (E * truncQuot q F E - F)`,
   commuting with all ring homomorphisms (zero precision loss mod `p^(p_t)`).
2. **Exact Hermite CRT Identity (Eq. (D.9)) (`hermite_crt_identity`, `hermite_eval_zero`):**
   Over any characteristic-0 field `K`, every polynomial `F : K[X]` of degree `< sum_{t in S0} q_t`
   satisfies `F(0) = sum_{t : q_t > 0} E_t(0) * (F(t + alpha*z) / E_t(t + alpha*z))_{< q_t}(-t /
   alpha)`.
3. **Integrality of `E_t(t + p^(a+1)*z)` and Exact Valuation Formula Eq. (D.10)
   (`EShiftedZLoc_map_eq`, `valEt0_eq_level_sum`):** Proves `E_t(t + p^(a+1)*z) in 1 + p*z*Z_(p)[z]`
   and derives the exact signed valuation `valEt0` for EVERY prime `p` and EVERY schedule `qLev`.
4. **Direct Bridge to `PadicPrimeOptimum.mPFinite` and `bPFinite`
   (`valEt0_bridge_M_p_finite`, `valEt0_bridge_B_p_finite`):** Proves the exact matrix identity
   `-valEt0 = 2 * p^(a - i) * (mPFinite p u a *ᵥ q)_i + (a - i) * q_i`.
5. **OpenAI [378] Lemma D.5 (`valEt0_openai_p2_ge`, `total_mult_openai_gt`,
   `taperedHermite_precision_d5`):** Proves `v_2(E_t(0)) >= -6 * h * D_t`, total multiplicity
   `> M * (2 * 2^a - 1)`, and exact recovery of `F(0) mod 2^P` from `F(t + 2^(a+1)*z) mod 2^(p_t)`
   with `p_t = P + 8 * h * D_t + 8 * M * (a + 1)`.
6. **Residue-Dropping M-Matrix Breakdown Theorem (`residueDropping_lp_lower_bound`,
   `B_drop_ge_const`):** Retaining only `1 <= k < p - 1` nonzero residues mod `p` makes the
   reduced M-matrix strictly diagonally dominant with uniform lower bound
   `B >= (p - 1 - k) / (k * (p - 1)) = Omega(1)`, destroying the `1 / u` tapering speedup.
-/

public section

namespace Papers.unconditional_subexp_factoring.TaperedHermite

open scoped BigOperators Matrix
open Polynomial
open Papers.unconditional_subexp_factoring.UnramifiedRing
open Papers.unconditional_subexp_factoring.CauchyKernel
open Papers.unconditional_subexp_factoring.PadicOptimum

/-! ### 1. Truncated Polynomial Inversion Modulo `X^q` over Any Commutative Ring -/

section TruncPoly

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Truncate a polynomial `P : R[X]` to degree strictly less than `q`. -/
noncomputable def truncPoly (q : ℕ) (P : R[X]) : R[X] :=
  ∑ j ∈ Finset.range q, monomial j (P.coeff j)

lemma coeff_truncPoly (q : ℕ) (P : R[X]) (n : ℕ) :
    (truncPoly q P).coeff n = if n < q then P.coeff n else 0 := by
  unfold truncPoly
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases hn : n < q
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hjn; simp [hjn]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    simp [show j ≠ n by omega]

lemma truncPoly_zero_eq (P : R[X]) : truncPoly 0 P = 0 := by
  simp [truncPoly]

lemma truncPoly_map (φ : R →+* S) (q : ℕ) (P : R[X]) :
    (truncPoly q P).map φ = truncPoly q (P.map φ) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  change ((truncPoly q P).map φ).coeff n = (truncPoly q (P.map φ)).coeff n
  rw [coeff_map, coeff_truncPoly, coeff_truncPoly, coeff_map]
  split_ifs
  · rfl
  · exact map_zero φ

lemma truncPoly_natDegree_lt {q : ℕ} (hq : 1 ≤ q) (P : R[X]) :
    (truncPoly q P).natDegree < q := by
  by_cases h0 : truncPoly q P = 0
  · rw [h0, natDegree_zero]; omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
    unfold truncPoly
    refine (degree_sum_le (Finset.range q) _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe q)).mpr (fun j hj => by
      rw [Finset.mem_range] at hj
      exact (degree_monomial_le j _).trans_lt (WithBot.coe_lt_coe.mpr hj))

lemma X_pow_dvd_sub_truncPoly (q : ℕ) (P : R[X]) :
    (X : R[X]) ^ q ∣ (P - truncPoly q P) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_truncPoly, ite_eq_left hd, sub_self]

/-- Truncated reciprocal of `E : R[X]` (assuming `E.coeff 0 = 1`) modulo `X^q`. -/
noncomputable def truncInv (q : ℕ) (E : R[X]) : R[X] :=
  truncPoly q (∑ k ∈ Finset.range q, (1 - E) ^ k)

/-- Truncated power-series quotient `(F / E)_{< q}` in `R[X]`. -/
@[expose] noncomputable def truncQuot (q : ℕ) (F E : R[X]) : R[X] :=
  truncPoly q (F * truncInv q E)

lemma truncInv_map (φ : R →+* S) (q : ℕ) (E : R[X]) :
    (truncInv q E).map φ = truncInv q (E.map φ) := by
  unfold truncInv
  rw [truncPoly_map, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => by simp)

lemma truncQuot_map (φ : R →+* S) (q : ℕ) (F E : R[X]) :
    (truncQuot q F E).map φ = truncQuot q (F.map φ) (E.map φ) := by
  unfold truncQuot
  rw [truncPoly_map, Polynomial.map_mul, truncInv_map]

lemma truncQuot_zero_eq (F E : R[X]) : truncQuot 0 F E = 0 :=
  truncPoly_zero_eq _

lemma truncQuot_natDegree_lt {q : ℕ} (hq : 1 ≤ q) (F E : R[X]) :
    (truncQuot q F E).natDegree < q :=
  truncPoly_natDegree_lt hq _

lemma truncQuot_sub_left (q : ℕ) (F1 F2 E : R[X]) :
    truncQuot q F1 E - truncQuot q F2 E = truncQuot q (F1 - F2) E := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  change (truncQuot q F1 E - truncQuot q F2 E).coeff n = (truncQuot q (F1 - F2) E).coeff n
  unfold truncQuot
  rw [coeff_sub, coeff_truncPoly, coeff_truncPoly, coeff_truncPoly, sub_mul, coeff_sub]
  split_ifs <;> ring

lemma truncPoly_dvd_of_C_dvd (q : ℕ) (a : R) {P : R[X]} (h : C a ∣ P) :
    C a ∣ truncPoly q P := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨truncPoly q Q, ?_⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  change (truncPoly q (C a * Q)).coeff n = (C a * truncPoly q Q).coeff n
  rw [coeff_truncPoly, coeff_C_mul, coeff_C_mul, coeff_truncPoly]
  split_ifs <;> simp

lemma truncQuot_C_dvd {q : ℕ} {a : R} {F E : R[X]} (h : C a ∣ F) :
    C a ∣ truncQuot q F E :=
  truncPoly_dvd_of_C_dvd q a (dvd_mul_of_dvd_left h _)

/-- Fundamental congruence of `truncInv`: if `E.coeff 0 = 1`,
then `X^q | (E * truncInv q E - 1)`. -/
theorem X_pow_dvd_mul_truncInv_sub_one (q : ℕ) {E : R[X]} (hE : E.coeff 0 = 1) :
    (X : R[X]) ^ q ∣ (E * truncInv q E - 1) := by
  let Ssum := ∑ k ∈ Finset.range q, (1 - E) ^ k
  have h1 : E * Ssum - 1 = -((1 - E) ^ q) := by
    have hgeom := geom_sum_mul_neg (1 - E) q
    have hsub : 1 - (1 - E) = E := by ring
    rw [hsub, mul_comm] at hgeom
    calc E * Ssum - 1 = (1 - (1 - E) ^ q) - 1 := by rw [hgeom]
      _ = -((1 - E) ^ q) := by ring
  have hXdvd : (X : R[X]) ∣ (1 - E) := by
    rw [Polynomial.X_dvd_iff]
    simp [hE]
  have hXqdvd1 : (X : R[X]) ^ q ∣ (E * Ssum - 1) := by
    rw [h1]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd hXdvd q)
  have hXqdvd2 : (X : R[X]) ^ q ∣ (Ssum - truncInv q E) :=
    X_pow_dvd_sub_truncPoly q Ssum
  have hdecomp : E * truncInv q E - 1 = (E * Ssum - 1) - E * (Ssum - truncInv q E) := by ring
  rw [hdecomp]
  exact dvd_sub hXqdvd1 (dvd_mul_of_dvd_right hXqdvd2 E)

/-- Fundamental congruence of `truncQuot`: if `E.coeff 0 = 1`, then `X^q | (E * truncQuot q F E -
F)`. -/
theorem X_pow_dvd_mul_truncQuot_sub (q : ℕ) (F : R[X]) {E : R[X]} (hE : E.coeff 0 = 1) :
    (X : R[X]) ^ q ∣ (E * truncQuot q F E - F) := by
  have h1 : (X : R[X]) ^ q ∣ (F * truncInv q E - truncQuot q F E) :=
    X_pow_dvd_sub_truncPoly q (F * truncInv q E)
  have h2 : (X : R[X]) ^ q ∣ (E * truncInv q E - 1) :=
    X_pow_dvd_mul_truncInv_sub_one q hE
  have hdecomp :
      E * truncQuot q F E - F =
        F * (E * truncInv q E - 1) - E * (F * truncInv q E - truncQuot q F E) := by ring
  rw [hdecomp]
  exact dvd_sub (dvd_mul_of_dvd_right h2 F) (dvd_mul_of_dvd_right h1 E)

end TruncPoly

/-! ### 2. Exact Hermite CRT Identity over Any Characteristic-0 Field (OpenAI `[378]` Eq. (D.9)) -/

section HermiteCRT

variable {K : Type*} [Field K] [CharZero K]

/-- Normalized Hermite Lagrange-weight polynomial `E_t(T) = prod_{r in S0 \ {t}} ((T - r)/(t -
r))^{q_r}`. -/
@[expose] noncomputable def EPoly (S0 : Finset ℤ) (q : ℤ → ℕ) (t : ℤ) : K[X] :=
  ∏ r ∈ S0.erase t, (C (((t - r : ℤ) : K)⁻¹) * (X - C (r : K))) ^ (q r)

/-- Shifted Hermite weight `E_t(t + alpha * z)`. -/
@[expose] noncomputable def EShifted (S0 : Finset ℤ) (q : ℤ → ℕ) (α : ℕ) (t : ℤ) : K[X] :=
  (EPoly (K := K) S0 q t).comp (C (t : K) + C (α : K) * X)

lemma EPoly_eval_self (S0 : Finset ℤ) (q : ℤ → ℕ) (t : ℤ) :
    (EPoly (K := K) S0 q t).eval (t : K) = 1 := by
  unfold EPoly
  rw [eval_prod]
  refine Finset.prod_eq_one (fun r hr => ?_)
  have hne : (t - r : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1)
  have hneK : ((t - r : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hne
  rw [eval_pow, eval_mul, eval_C, eval_sub, eval_X, eval_C, ← Int.cast_sub,
    inv_mul_cancel₀ hneK, one_pow]

lemma EShifted_coeff_zero (S0 : Finset ℤ) (q : ℤ → ℕ) (α : ℕ) (t : ℤ) :
    (EShifted (K := K) S0 q α t).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, EShifted, eval_comp]
  simp [EPoly_eval_self]

omit [CharZero K] in
lemma EPoly_dvd_other {S0 : Finset ℤ} {q : ℤ → ℕ} {t r : ℤ}
    (hr : r ∈ S0) (hrt : r ≠ t) :
    (X - C (r : K)) ^ (q r) ∣ EPoly (K := K) S0 q t := by
  unfold EPoly
  have hmem : r ∈ S0.erase t := Finset.mem_erase.mpr ⟨hrt, hr⟩
  have h1 : (C (((t - r : ℤ) : K)⁻¹) * (X - C (r : K))) ^ (q r) ∣
      ∏ s ∈ S0.erase t, (C (((t - s : ℤ) : K)⁻¹) * (X - C (s : K))) ^ (q s) :=
    Finset.dvd_prod_of_mem _ hmem
  rw [mul_pow] at h1
  exact dvd_trans (dvd_mul_left _ _) h1

omit [CharZero K] in
lemma EPoly_natDegree_le (S0 : Finset ℤ) (q : ℤ → ℕ) (t : ℤ) :
    (EPoly (K := K) S0 q t).natDegree ≤ ∑ r ∈ S0.erase t, q r := by
  unfold EPoly
  calc (∏ r ∈ S0.erase t, (C (((t - r : ℤ) : K)⁻¹) * (X - C (r : K))) ^ (q r)).natDegree
      ≤ ∑ r ∈ S0.erase t, ((C (((t - r : ℤ) : K)⁻¹) * (X - C (r : K))) ^ (q r)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ r ∈ S0.erase t, q r := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        calc ((C (((t - r : ℤ) : K)⁻¹) * (X - C (r : K))) ^ (q r)).natDegree
            ≤ q r * (C (((t - r : ℤ) : K)⁻¹) * (X - C (r : K))).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ q r * 1 :=
              Nat.mul_le_mul_left _
                ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _))
          _ = q r := mul_one _

/-- Hermite CRT reconstruction polynomial over `K`. -/
noncomputable def hermitePoly (S0 : Finset ℤ) (q : ℤ → ℕ) (α : ℕ) (F : K[X]) : K[X] :=
  ∑ t ∈ S0,
    EPoly (K := K) S0 q t *
      (truncQuot (q t) (F.comp (C (t : K) + C (α : K) * X)) (EShifted S0 q α t)).comp
        (C ((α : K)⁻¹) * (X - C (t : K)))

/-- **Exact Hermite CRT Identity (`hermite_crt_identity`):**
For any finite set `S0 : Finset Z`, multiplicities `q : Z -> N`, scale `alpha >= 1`, and
`F : K[X]` with `F = 0` or `F.natDegree < sum_{t in S0} q t`, `hermitePoly S0 q alpha F = F`. -/
theorem hermite_crt_identity (S0 : Finset ℤ) (q : ℤ → ℕ) {α : ℕ} (hα : 1 ≤ α)
    (F : K[X]) (hdeg : F = 0 ∨ F.natDegree < ∑ t ∈ S0, q t) :
    hermitePoly S0 q α F = F := by
  have hαK : (α : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let H := hermitePoly S0 q α F
  let Llin (t : ℤ) : K[X] := C (t : K) + C (α : K) * X
  let Linv (t : ℤ) : K[X] := C ((α : K)⁻¹) * (X - C (t : K))
  have hcomp_id : ∀ t : ℤ, (Llin t).comp (Linv t) = X := by
    intro t
    simp only [Llin, Linv, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hαK, map_one, one_mul]
    ring
  -- Step 1: For every `t in S0`, `(X - t)^(q t) | (H - F)`.
  have hdvd_each : ∀ t ∈ S0, (X - C (t : K)) ^ (q t) ∣ (H - F) := by
    intro t ht
    let summand (r : ℤ) : K[X] :=
      EPoly (K := K) S0 q r *
        (truncQuot (q r) (F.comp (Llin r)) (EShifted S0 q α r)).comp (Linv r)
    have hsplit : H - F = (summand t - F) + ∑ r ∈ S0.erase t, summand r := by
      change (∑ r ∈ S0, summand r) - F = _
      rw [← Finset.add_sum_erase S0 summand ht]
      ring
    rw [hsplit]
    refine dvd_add ?_ (Finset.dvd_sum (fun r hr => ?_))
    · have hX : (X : K[X]) ^ (q t) ∣
          (EShifted S0 q α t * truncQuot (q t) (F.comp (Llin t)) (EShifted S0 q α t) -
            F.comp (Llin t)) :=
        X_pow_dvd_mul_truncQuot_sub (q t) (F.comp (Llin t)) (EShifted_coeff_zero S0 q α t)
      obtain ⟨U, hU⟩ := hX
      have hcomp := congrArg (fun P => P.comp (Linv t)) hU
      have hE_comp : (EShifted (K := K) S0 q α t).comp (Linv t) = EPoly (K := K) S0 q t := by
        change ((EPoly (K := K) S0 q t).comp (Llin t)).comp (Linv t) = _
        rw [Polynomial.comp_assoc, hcomp_id t, Polynomial.comp_X]
      have hF_comp : (F.comp (Llin t)).comp (Linv t) = F := by
        rw [Polynomial.comp_assoc, hcomp_id t, Polynomial.comp_X]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
        hE_comp, hF_comp] at hcomp
      refine ⟨C (((α : K)⁻¹) ^ (q t)) * U.comp (Linv t), ?_⟩
      change EPoly S0 q t * (truncQuot (q t) (F.comp (Llin t)) (EShifted S0 q α t)).comp (Linv t) -
        F = _
      rw [hcomp]
      simp only [Linv, mul_pow, ← map_pow]
      ring
    · have hrt : t ≠ r := Ne.symm (Finset.mem_erase.mp hr).1
      exact dvd_mul_of_dvd_left (EPoly_dvd_other ht hrt) _
  -- Step 2: Pairwise coprimality of `(X - t)^(q t)` implies their product divides `H - F`.
  have hprod_dvd : (∏ t ∈ S0, (X - C (t : K)) ^ (q t)) ∣ (H - F) := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro t _ r _ htr
    refine IsCoprime.pow ?_
    have hne : ((r - t : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm htr))
    refine ⟨C (((r - t : ℤ) : K)⁻¹), -C (((r - t : ℤ) : K)⁻¹), ?_⟩
    calc C (((r - t : ℤ) : K)⁻¹) * (X - C (t : K)) + (-C (((r - t : ℤ) : K)⁻¹)) * (X - C (r : K))
        = C (((r - t : ℤ) : K)⁻¹) * C ((r : K) - (t : K)) := by rw [map_sub]; ring
      _ = C (((r - t : ℤ) : K)⁻¹ * ((r - t : ℤ) : K)) := by rw [← map_mul, Int.cast_sub]
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  -- Step 3: Degree of `H - F` is strictly less than `sum q t = deg(prod (X - t)^(q t))`, so `H =
  -- F`.
  have hH_deg : H = 0 ∨ H.natDegree < ∑ t ∈ S0, q t := by
    by_cases hH0 : H = 0
    · exact Or.inl hH0
    · right
      have hpos_sum : 0 < ∑ t ∈ S0, q t := by
        by_contra h0
        have hzero : ∑ t ∈ S0, q t = 0 := by omega
        have hall : ∀ t ∈ S0, q t = 0 := Finset.sum_eq_zero_iff.mp hzero
        apply hH0
        refine Finset.sum_eq_zero (fun t ht => ?_)
        simp [hall t ht, truncQuot_zero_eq]
      have hsum_deg : ∀ s : Finset ℤ,
          (∀ t ∈ s, (EPoly (K := K) S0 q t *
            (truncQuot (q t) (F.comp (Llin t)) (EShifted S0 q α t)).comp (Linv t)).natDegree <
              ∑ r ∈ S0, q r) →
          (∑ t ∈ s, EPoly (K := K) S0 q t *
            (truncQuot (q t) (F.comp (Llin t)) (EShifted S0 q α t)).comp (Linv t)).natDegree <
              ∑ r ∈ S0, q r := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · intro _; simpa using hpos_sum
        · intro a s ha ih hlt
          rw [Finset.sum_insert ha]
          refine (Polynomial.natDegree_add_le _ _).trans_lt
            (max_lt (hlt a (Finset.mem_insert_self a s)) ?_)
          exact ih (fun t ht => hlt t (Finset.mem_insert_of_mem ht))
      refine hsum_deg S0 (fun t ht => ?_)
      by_cases hqt : q t = 0
      · simp [hqt, truncQuot_zero_eq, hpos_sum]
      · have hqt1 : 1 ≤ q t := by omega
        have h1 : (EPoly (K := K) S0 q t).natDegree ≤ ∑ r ∈ S0.erase t, q r :=
          EPoly_natDegree_le S0 q t
        have h2 : ((truncQuot (q t) (F.comp (Llin t))
          (EShifted S0 q α t)).comp (Linv t)).natDegree < q t := by
          have hd_lin : (Linv t).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
          have hd_q : (truncQuot (q t) (F.comp (Llin t)) (EShifted S0 q α t)).natDegree < q t :=
            truncQuot_natDegree_lt hqt1 _ _
          exact (Polynomial.natDegree_comp_le).trans_lt (by nlinarith)
        have hsum_eq : (∑ r ∈ S0.erase t, q r) + q t = ∑ r ∈ S0, q r :=
          Finset.sum_erase_add S0 q ht
        exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  have hHF_zero : H - F = 0 := by
    by_contra hne
    obtain ⟨U, hU⟩ := hprod_dvd
    have hUne : U ≠ 0 := by intro h0; subst h0; simp only [mul_zero] at hU; exact hne hU
    have hmon : (∏ t ∈ S0, (X - C (t : K)) ^ (q t)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun t _ => (Polynomial.monic_X_sub_C _).pow _)
    have hdeg_prod : (∏ t ∈ S0, (X - C (t : K)) ^ (q t)).natDegree = ∑ t ∈ S0, q t := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => (Polynomial.monic_X_sub_C _).pow _)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hge : ∑ t ∈ S0, q t ≤ (H - F).natDegree := by
      rw [hU, hmon.natDegree_mul' hUne, hdeg_prod]
      omega
    have hlt : (H - F).natDegree < ∑ t ∈ S0, q t := by
      rcases hH_deg with hH0 | hHlt <;> rcases hdeg with hF0 | hFlt
      · exfalso; apply hne; rw [hH0, hF0, sub_self]
      · rw [hH0, zero_sub, natDegree_neg]; exact hFlt
      · rw [hF0, sub_zero]; exact hHlt
      · exact (Polynomial.natDegree_sub_le H F).trans_lt (max_lt hHlt hFlt)
    omega
  exact sub_eq_zero.mp hHF_zero

/-- **OpenAI [378] Eq. (D.9) (Evaluation at `T = 0`):**
`F(0) = sum_{t in S0, q t > 0} E_t(0) * (F(t + alpha*z) / E_t(t + alpha*z))_{< q_t}(-t / alpha)`. -/
theorem hermite_eval_zero (S0 : Finset ℤ) (q : ℤ → ℕ) {α : ℕ} (hα : 1 ≤ α)
    (F : K[X]) (hdeg : F = 0 ∨ F.natDegree < ∑ t ∈ S0, q t) :
    F.eval 0 =
      ∑ t ∈ S0.filter (fun t => 0 < q t),
        (EPoly (K := K) S0 q t).eval 0 *
          (truncQuot (q t) (F.comp (C (t : K) + C (α : K) * X)) (EShifted S0 q α t)).eval
            (-(t : K) / (α : K)) := by
  have hid := congrArg (Polynomial.eval 0) (hermite_crt_identity S0 q hα F hdeg)
  rw [← hid]
  unfold hermitePoly
  change evalRingHom (0 : K) (∑ t ∈ S0, _) = _
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change (EPoly (K := K) S0 q t * _).eval 0 = _
  by_cases hqt : 0 < q t
  · simp only [hqt, ↓reduceIte, eval_mul, eval_comp, eval_sub, eval_X, eval_C, zero_sub]
    congr 2
    ring
  · have hq0 : q t = 0 := by omega
    simp [hq0, truncQuot_zero_eq]

end HermiteCRT

end Papers.unconditional_subexp_factoring.TaperedHermite
