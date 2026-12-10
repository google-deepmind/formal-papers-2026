module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.TaperedHermitePoly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tapered Hermite Precision Control (OpenAI [378] Lemma D.5) and M-Matrix Breakdown

Continuation of `TaperedHermitePoly`: establishes integrality of `E_t(t + p^(a+1)*z)`,
exact valuation formula Eq. (D.10), bridge to `PadicOptimum.mPFinite` and `bPFinite`,
OpenAI [378] Lemma D.5 (`taperedHermite_precision_d5`), and the Residue-Dropping
M-Matrix Breakdown Theorem.
-/

public section

namespace Papers.unconditional_subexp_factoring.TaperedHermite

open scoped BigOperators Matrix
open Polynomial
open Papers.unconditional_subexp_factoring.UnramifiedRing
open Papers.unconditional_subexp_factoring.CauchyKernel
open Papers.unconditional_subexp_factoring.PadicOptimum

/-! ### 3. Integrality of `E_t(t + p^(a+1)*z)`, Exact Eq. (D.10), and Bridge to `mPFinite` -/

/-- Exact signed `p`-adic valuation `v_p(E_t(0))` for a level-dependent multiplicity schedule
`qLev`. -/
def valEt0 (p a : ℕ) (qLev : ℕ → ℕ) (t : ℤ) : ℤ :=
  ∑ r ∈ ((gridS p a).erase 0).erase t,
    (qLev (intVal p r) : ℤ) * ((intVal p r : ℤ) - (intVal p (t - r) : ℤ))

/-- Ultrametric inequality for integer `p`-adic valuation `intVal`. -/
lemma intVal_sub_eq_of_lt {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) (hlt : intVal p b < intVal p a) :
    intVal p (a - b) = intVal p b := by
  set vb := intVal p b
  have hdvd_b : ((p : ℤ) ^ vb) ∣ b := pow_intVal_dvd_int p b
  have hdvd_a1 : ((p : ℤ) ^ (vb + 1)) ∣ a :=
    (pow_dvd_int_iff_le_intVal hp ha (vb + 1)).mpr hlt
  have hdvd_a : ((p : ℤ) ^ vb) ∣ a :=
    dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ _)) hdvd_a1
  have hge : vb ≤ intVal p (a - b) :=
    (pow_dvd_int_iff_le_intVal hp hab vb).mp (dvd_sub hdvd_a hdvd_b)
  have hle : ¬ (vb + 1 ≤ intVal p (a - b)) := by
    intro h1
    have hdvd_ab : ((p : ℤ) ^ (vb + 1)) ∣ (a - b) :=
      (pow_dvd_int_iff_le_intVal hp hab (vb + 1)).mpr h1
    have hdvd_b1 : ((p : ℤ) ^ (vb + 1)) ∣ b := by
      have : b = a - (a - b) := by ring
      rw [this]
      exact dvd_sub hdvd_a1 hdvd_ab
    have hcontra := (pow_dvd_int_iff_le_intVal hp hb (vb + 1)).mp hdvd_b1
    omega
  omega

lemma min_le_intVal_sub {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a - b ≠ 0) :
    min (intVal p a) (intVal p b) ≤ intVal p (a - b) := by
  have hd1 : ((p : ℤ) ^ min (intVal p a) (intVal p b)) ∣ a :=
    dvd_trans (pow_dvd_pow (p : ℤ) (min_le_left _ _)) (pow_intVal_dvd_int p a)
  have hd2 : ((p : ℤ) ^ min (intVal p a) (intVal p b)) ∣ b :=
    dvd_trans (pow_dvd_pow (p : ℤ) (min_le_right _ _)) (pow_intVal_dvd_int p b)
  exact (pow_dvd_int_iff_le_intVal hp hab _).mp (dvd_sub hd1 hd2)

/-- Helper: `E_t(t + p^(a+1)*z)` has all coefficients in `Z_(p)` and constant term `1`. -/
lemma one_add_alpha_div_sub_mem_ZLoc (p a : ℕ) [hp : Fact p.Prime] {t r : ℤ}
    (ht : t ∈ gridS p a) (hr : r ∈ gridS p a) (hne : t ≠ r) :
    (((p ^ (a + 1) : ℕ) : ℚ) / ((t - r : ℤ) : ℚ)) ∈ ZLoc p := by
  have htr : t - r ≠ 0 := sub_ne_zero.mpr hne
  have hle : intVal p (t - r) ≤ a := intVal_sub_le hp.out ht hr hne
  set v := intVal p (t - r)
  set u : ℤ := (t - r) / (p : ℤ) ^ v
  have hu_mul : (p : ℤ) ^ v * u = t - r := Int.mul_ediv_cancel' (pow_intVal_dvd_int p (t - r))
  have hu_not : ¬ ((p : ℤ) ∣ u) := by
    rintro ⟨w, hw⟩
    have hdvd : ((p : ℤ) ^ (v + 1)) ∣ (t - r) := by
      refine ⟨w, ?_⟩
      calc t - r = (p : ℤ) ^ v * u := hu_mul.symm
        _ = (p : ℤ) ^ v * ((p : ℤ) * w) := by rw [hw]
        _ = (p : ℤ) ^ (v + 1) * w := by rw [pow_succ]; ring
    have hcontra := (pow_dvd_int_iff_le_intVal hp.out htr (v + 1)).mp hdvd
    omega
  have hu_zloc : ¬ ((p : ZLoc p) ∣ (u : ZLoc p)) := by
    intro h
    have h1 : ((p : ZLoc p) ^ 1 ∣ (u : ZLoc p)) := by simpa using h
    exact hu_not (by simpa using (ZLoc.pow_dvd_iff p 1 (u : ZLoc p)).mp h1)
  obtain ⟨invu, hinvu⟩ := isUnit_iff_exists_inv.mp (ZLoc.isUnit_of_not_dvd p hu_zloc)
  have hu_ne : (u : ℚ) ≠ 0 := by
    intro h0; have : u = 0 := by exact_mod_cast h0
    exact hu_not (by rw [this]; exact dvd_zero _)
  have hinv_eq : (u : ℚ)⁻¹ = invu.1 := by
    have hmul : (u : ℚ) * invu.1 = 1 := by
      have := congrArg Subtype.val hinvu
      simpa using this
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hrew : (((p ^ (a + 1) : ℕ) : ℚ) / ((t - r : ℤ) : ℚ)) =
      ((p : ℚ) ^ (a + 1 - v)) * invu.1 := by
    have htr_q : ((t - r : ℤ) : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by
      have : (((p : ℤ) ^ v * u : ℤ) : ℚ) = ((t - r : ℤ) : ℚ) := by exact_mod_cast hu_mul
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
      exact this.symm
    have hpow : ((p ^ (a + 1) : ℕ) : ℚ) = (p : ℚ) ^ v * (p : ℚ) ^ (a + 1 - v) := by
      rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le (by omega)]
    have hpv : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [hpow, htr_q, ← hinv_eq]
    field_simp [hpv, hu_ne]
  rw [hrew]
  have hp_mem : (p : ℚ) ∈ ZLoc p := by simp
  exact (ZLoc p).mul_mem ((ZLoc p).pow_mem hp_mem _) invu.2

/-- Explicit `Z_(p)[z]` lift of `E_t(t + p^(a+1)*z)` with constant term `1`. -/
noncomputable def EShiftedZLoc (p a : ℕ) [hp : Fact p.Prime] (q : ℤ → ℕ)
    (t : ℤ) (ht : t ∈ gridS p a) : (ZLoc p)[X] :=
  ∏ r ∈ ((gridS p a).erase 0).erase t,
    (1 + C (if hr : r ∈ ((gridS p a).erase 0).erase t then
      ⟨((p ^ (a + 1) : ℕ) : ℚ) / ((t - r : ℤ) : ℚ),
        one_add_alpha_div_sub_mem_ZLoc p a ht
          (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
          (Ne.symm (Finset.mem_erase.mp hr).1)⟩
      else 0) * X) ^ (q r)

lemma EShiftedZLoc_coeff_zero (p a : ℕ) [Fact p.Prime] (q : ℤ → ℕ)
    (t : ℤ) (ht : t ∈ gridS p a) :
    (EShiftedZLoc p a q t ht).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold EShiftedZLoc
  rw [eval_prod]
  refine Finset.prod_eq_one (fun r _ => by simp)

/-- `EShiftedZLoc` maps directly onto `EShifted` over `Q[z]` (integrality of `E_t(t + alpha*z)`). -/
theorem EShiftedZLoc_map_eq (p a : ℕ) [Fact p.Prime] (q : ℤ → ℕ)
    (t : ℤ) (ht : t ∈ gridS p a) :
    (EShiftedZLoc p a q t ht).map (ZLoc p).subtype =
      EShifted (K := ℚ) ((gridS p a).erase 0) q (p ^ (a + 1)) t := by
  unfold EShiftedZLoc EShifted EPoly
  rw [Polynomial.map_prod, Polynomial.prod_comp]
  refine Finset.prod_congr rfl (fun r hr => ?_)
  have hne : ((t - r : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1))
  simp only [hr, ↓reduceDIte, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.pow_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp]
  congr 1
  change 1 + C (((p ^ (a + 1) : ℕ) : ℚ) / ((t - r : ℤ) : ℚ)) * X =
    C (((t - r : ℤ) : ℚ)⁻¹) * (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (r : ℚ))
  have h1 : C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (r : ℚ) =
      C ((t - r : ℤ) : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X := by
    rw [Int.cast_sub, map_sub]; ring
  rw [h1, mul_add, ← map_mul, inv_mul_cancel₀ hne, map_one, ← mul_assoc, ← map_mul, div_eq_inv_mul]

/-- **Exact Level-Sum Valuation Formula (Generalization of OpenAI [378] Eq. (D.10) to Every Prime
`p`):**
For every prime `p`, every `a : N`, every `t in S \ {0}` with `i = v_p(t)`, and every schedule
`qLev`:
`valEt0 p a qLev t =
  sum_{j=1}^{a-1-i} 2*(p-1)*p^(a-1-i-j) * j * (qLev (i+j) - qLev i) +
    (a - i) * (qLev a - qLev i)`. -/
theorem valEt0_eq_level_sum {p a : ℕ} (hp : p.Prime) (qLev : ℕ → ℕ)
    {t : ℤ} (ht : t ∈ (gridS p a).erase 0) :
    let i := intVal p t
    valEt0 p a qLev t =
      (∑ j ∈ Finset.Ico 1 (a - i),
        (2 * (p - 1) * p ^ (a - 1 - i - j) : ℤ) * (j : ℤ) * ((qLev (i + j) : ℤ) - (qLev i : ℤ))) +
      ((a - i : ℕ) : ℤ) * ((qLev a : ℤ) - (qLev i : ℤ)) := by
  intro i
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have htS : t ∈ gridS p a := (Finset.mem_erase.mp ht).2
  have hi_le : i ≤ a := by
    have h0S := zero_mem_gridS hp a
    have h := intVal_sub_le hp h0S htS (Ne.symm ht0)
    simpa [i, intVal_neg] using h
  -- Partition `((gridS p a).erase 0).erase t` into `v(r) > i`, `v(r) = i`, `v(r) < i`
  set T := ((gridS p a).erase 0).erase t
  have hterm_lt : ∀ r ∈ T, intVal p r < i →
      (qLev (intVal p r) : ℤ) * ((intVal p r : ℤ) - (intVal p (t - r) : ℤ)) = 0 := by
    intro r hr hlt
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hrt : t - r ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1)
    rw [intVal_sub_eq_of_lt hp ht0 hr0 hrt hlt, sub_self, mul_zero]
  have hterm_gt : ∀ r ∈ T, i < intVal p r →
      (qLev (intVal p r) : ℤ) * ((intVal p r : ℤ) - (intVal p (t - r) : ℤ)) =
        (qLev (intVal p r) : ℤ) * ((intVal p r - i : ℕ) : ℤ) := by
    intro r hr hgt
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hrt : r - t ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hr).1
    have hval : intVal p (t - r) = i := by
      have h1 : t - r = -(r - t) := by ring
      rw [h1, intVal_neg]
      exact intVal_sub_eq_of_lt hp hr0 ht0 hrt hgt
    rw [hval, Nat.cast_sub (le_of_lt hgt)]
  -- Split `valEt0` into positive (`v(r) > i`) and negative (`v(r) = i`, `v(t - r) > i`) parts
  have hsplit_sum :
      valEt0 p a qLev t =
        (∑ r ∈ T.filter (fun r => i < intVal p r),
          (qLev (intVal p r) : ℤ) * ((intVal p r - i : ℕ) : ℤ)) -
        (∑ r ∈ T.filter (fun r => intVal p r = i ∧ i < intVal p (t - r)),
          (qLev i : ℤ) * ((intVal p (t - r) - i : ℕ) : ℤ)) := by
    unfold valEt0
    have hpart : ∀ r ∈ T,
        (qLev (intVal p r) : ℤ) * ((intVal p r : ℤ) - (intVal p (t - r) : ℤ)) =
          (if i < intVal p r then (qLev (intVal p r) : ℤ) * ((intVal p r - i : ℕ) : ℤ) else 0) -
          (if intVal p r = i ∧ i < intVal p (t - r) then
            (qLev i : ℤ) * ((intVal p (t - r) - i : ℕ) : ℤ) else 0) := by
      intro r hr
      rcases lt_trichotomy (intVal p r) i with hlt | heq | hgt
      · have h1 : ¬ i < intVal p r := by omega
        have h2 : ¬ (intVal p r = i ∧ i < intVal p (t - r)) := by omega
        simp only [h1, h2, ↓reduceIte, sub_self]
        exact hterm_lt r hr hlt
      · have h1 : ¬ i < intVal p r := by omega
        simp only [h1, ↓reduceIte, zero_sub]
        have hrt : t - r ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1)
        have hmin : i ≤ intVal p (t - r) := by
          have := min_le_intVal_sub hp hrt
          rw [heq, min_self] at this
          exact this
        by_cases hgt2 : i < intVal p (t - r)
        · simp only [heq, hgt2, and_self, ↓reduceIte, Nat.cast_sub (le_of_lt hgt2)]
          ring
        · have heq2 : intVal p (t - r) = i := by omega
          simp [heq, heq2]
      · have h2 : ¬ (intVal p r = i ∧ i < intVal p (t - r)) := by omega
        simp only [hgt, h2, ↓reduceIte, sub_zero]
        exact hterm_gt r hr hgt
    rw [Finset.sum_congr rfl hpart, Finset.sum_sub_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
  -- Evaluate positive sum by fibers `j = intVal p r - i in Icc 1 (a - i)`
  have hpos_fib :
      ∑ r ∈ T.filter (fun r => i < intVal p r),
          (qLev (intVal p r) : ℤ) * ((intVal p r - i : ℕ) : ℤ) =
        ∑ j ∈ Finset.Icc 1 (a - i),
          ((T.filter (fun r => intVal p r = i + j)).card : ℤ) * ((qLev (i + j) : ℤ) * (j : ℤ)) := by
    have hmap :
        T.filter (fun r => i < intVal p r) =
          (Finset.Icc 1 (a - i)).biUnion (fun j => T.filter (fun r => intVal p r = i + j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hr, hgt⟩
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hrS : r ∈ gridS p a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        have hle : intVal p r ≤ a := by
          have h := intVal_sub_le hp (zero_mem_gridS hp a) hrS (Ne.symm hr0)
          simpa [intVal_neg] using h
        exact ⟨intVal p r - i, ⟨by omega, by omega⟩, hr, by omega⟩
      · rintro ⟨j, ⟨hj1, _⟩, hr, heq⟩
        exact ⟨hr, by omega⟩
    rw [hmap, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hconst : ∀ r ∈ T.filter (fun r => intVal p r = i + j),
          (qLev (intVal p r) : ℤ) * ((intVal p r - i : ℕ) : ℤ) = (qLev (i + j) : ℤ) * (j : ℤ) := by
        intro r hr
        have hv : intVal p r = i + j := (Finset.mem_filter.mp hr).2
        rw [hv, show i + j - i = j by omega]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (Finset.mem_filter.mp hr1).2
      have h2 := (Finset.mem_filter.mp hr2).2
      omega
  -- Evaluate negative sum by fibers `j = intVal p (t - r) - i in Icc 1 (a - i)`
  have hneg_fib :
      ∑ r ∈ T.filter (fun r => intVal p r = i ∧ i < intVal p (t - r)),
          (qLev i : ℤ) * ((intVal p (t - r) - i : ℕ) : ℤ) =
        ∑ j ∈ Finset.Icc 1 (a - i),
          ((T.filter (fun r => intVal p r = i ∧ intVal p (t - r) = i + j)).card : ℤ) *
            ((qLev i : ℤ) * (j : ℤ)) := by
    have hmap :
        T.filter (fun r => intVal p r = i ∧ i < intVal p (t - r)) =
          (Finset.Icc 1 (a - i)).biUnion
            (fun j => T.filter (fun r => intVal p r = i ∧ intVal p (t - r) = i + j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hr, heq, hgt⟩
        have hrt : t ≠ r := Ne.symm (Finset.mem_erase.mp hr).1
        have hrS : r ∈ gridS p a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        have hle := intVal_sub_le hp htS hrS hrt
        exact ⟨intVal p (t - r) - i, ⟨by omega, by omega⟩, hr, heq, by omega⟩
      · rintro ⟨j, ⟨hj1, _⟩, hr, heq, hv⟩
        exact ⟨hr, heq, by omega⟩
    rw [hmap, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hconst : ∀ r ∈ T.filter (fun r => intVal p r = i ∧ intVal p (t - r) = i + j),
          (qLev i : ℤ) * ((intVal p (t - r) - i : ℕ) : ℤ) = (qLev i : ℤ) * (j : ℤ) := by
        intro r hr
        have hv : intVal p (t - r) = i + j := (Finset.mem_filter.mp hr).2.2
        rw [hv, show i + j - i = j by omega]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (Finset.mem_filter.mp hr1).2.2
      have h2 := (Finset.mem_filter.mp hr2).2.2
      omega
  -- Compute exact cardinalities of both fibers using `card_gridS_erase_val_eq`
  have hcard_pos : ∀ j ∈ Finset.Icc 1 (a - i),
      (T.filter (fun r => intVal p r = i + j)).card =
        if j < a - i then 2 * (p - 1) * p ^ (a - 1 - i - j) else 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have heq_set :
        T.filter (fun r => intVal p r = i + j) =
          ((gridS p a).erase 0).filter (fun r => intVal p (0 - r) = i + j) := by
      ext r
      simp only [T, Finset.mem_filter, Finset.mem_erase, zero_sub, intVal_neg]
      constructor
      · rintro ⟨⟨_, hr0, hrS⟩, hv⟩; exact ⟨⟨hr0, hrS⟩, hv⟩
      · rintro ⟨⟨hr0, hrS⟩, hv⟩
        have hrt : r ≠ t := by intro heq; subst heq; change i = i + j at hv; omega
        exact ⟨⟨hrt, hr0, hrS⟩, hv⟩
    rw [heq_set, card_gridS_erase_val_eq hp (zero_mem_gridS hp a) (i + j)]
    by_cases hlt : j < a - i
    · have h1 : i + j < a := by omega
      have hsub : a - 1 - (i + j) = a - 1 - i - j := by omega
      simp [hlt, h1, hsub]
    · have h2 : i + j = a := by omega
      simp [hlt, h2]
  have hcard_neg : ∀ j ∈ Finset.Icc 1 (a - i),
      (T.filter (fun r => intVal p r = i ∧ intVal p (t - r) = i + j)).card =
        if j < a - i then 2 * (p - 1) * p ^ (a - 1 - i - j) else 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have heq_set :
        T.filter (fun r => intVal p r = i ∧ intVal p (t - r) = i + j) =
          ((gridS p a).erase t).filter (fun r => intVal p (t - r) = i + j) := by
      ext r
      simp only [T, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hrt, _, hrS⟩, _, hv⟩; exact ⟨⟨hrt, hrS⟩, hv⟩
      · rintro ⟨⟨hrt, hrS⟩, hv⟩
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; rw [sub_zero] at hv; change i = i + j at hv; omega
        have htr0 : t - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrt)
        have hri : intVal p r = i := by
          have hr_eq : r = -((t - r) - t) := by ring
          rw [hr_eq, intVal_neg]
          exact intVal_sub_eq_of_lt hp htr0 ht0 (by intro h; apply hr0; linarith) (by omega)
        exact ⟨⟨hrt, hr0, hrS⟩, hri, hv⟩
    rw [heq_set, card_gridS_erase_val_eq hp htS (i + j)]
    by_cases hlt : j < a - i
    · have h1 : i + j < a := by omega
      have hsub : a - 1 - (i + j) = a - 1 - i - j := by omega
      simp [hlt, h1, hsub]
    · have h2 : i + j = a := by omega
      simp [hlt, h2]
  rw [hsplit_sum, hpos_fib, hneg_fib, ← Finset.sum_sub_distrib]
  have hcomb :
      ∑ j ∈ Finset.Icc 1 (a - i),
          (((T.filter (fun r => intVal p r = i + j)).card : ℤ) * ((qLev (i + j) : ℤ) * (j : ℤ)) -
           ((T.filter (fun r => intVal p r = i ∧ intVal p (t - r) = i + j)).card : ℤ) *
            ((qLev i : ℤ) * (j : ℤ))) =
      ∑ j ∈ Finset.Icc 1 (a - i),
          ((if j < a - i then (2 * (p - 1) * p ^ (a - 1 - i - j) : ℤ) else 1) *
            (j : ℤ) * ((qLev (i + j) : ℤ) - (qLev i : ℤ))) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hcard_pos j hj, hcard_neg j hj]
    split_ifs
    · push_cast
      rw [Nat.cast_sub hp.one_le]
      push_cast
      ring
    · push_cast; ring
  rw [hcomb]
  by_cases hia : i = a
  · subst hia; simp
  · have hpos_ai : 1 ≤ a - i := by omega
    have hsplit_Icc : Finset.Icc 1 (a - i) = insert (a - i) (Finset.Ico 1 (a - i)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_Icc, Finset.sum_insert (by simp)]
    simp only [lt_irrefl, ↓reduceIte, one_mul, show i + (a - i) = a by omega]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    simp [hj.2]

/-- **Direct Bridge to `Papers.unconditional_subexp_factoring.PadicOptimum.mPFinite`:**
For every prime `p`, `1 <= u`, `u + 1 <= a`, schedule `qLev` supported on `< u`, and
`t in S \ {0}` with `i = v_p(t) < u`, the negated valuation `-valEt0` equals
`2 * p^(a - i) * (mPFinite p u a *ᵥ q)_i + (a - i) * q_i` EXACTLY! -/
theorem valEt0_bridge_M_p_finite {p u a : ℕ} (hp : p.Prime) (ha : u + 1 ≤ a)
    (qLev : ℕ → ℕ) (hsupp : ∀ k, u ≤ k → qLev k = 0)
    {t : ℤ} (ht : t ∈ (gridS p a).erase 0) (hi : intVal p t < u) :
    let i := intVal p t;
    -(valEt0 p a qLev t : ℝ) =
      2 * ((p : ℝ) ^ (a - i)) *
        ((mPFinite p u a *ᵥ (fun k : Fin u => (qLev k.val : ℝ))) ⟨i, hi⟩)
      + ((a - i : ℕ) : ℝ) * (qLev i : ℝ) := by
  intro i
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hval := valEt0_eq_level_sum hp qLev ht
  change valEt0 p a qLev t = _ at hval
  have hqa : qLev a = 0 := hsupp a (by omega)
  rw [hqa] at hval
  have hval_r : -(valEt0 p a qLev t : ℝ) =
      (∑ j ∈ Finset.Ico 1 (a - i),
        (2 * ((p : ℝ) - 1) * (p : ℝ) ^ (a - 1 - i - j)) * (j : ℝ) * ((qLev i : ℝ) - (qLev (i +
          j) : ℝ))) +
      ((a - i : ℕ) : ℝ) * (qLev i : ℝ) := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) hval
    rw [hcast]
    simp only [Nat.cast_zero, zero_sub, mul_neg, neg_add_rev, Int.cast_add, Int.cast_neg,
      neg_neg, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Int.cast_one]
    rw [add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hval_r]
  congr 1
  -- Expand `mPFinite p u a *ᵥ q` at row `i`
  have hmv :
      (mPFinite p u a *ᵥ (fun k : Fin u => (qLev k.val : ℝ))) ⟨i, hi⟩ =
        (∑ j ∈ Finset.range (a - i), wP p j) * (qLev i : ℝ) -
        ∑ j ∈ Finset.Ico 1 (u - i), wP p j * (qLev (i + j) : ℝ) := by
    change ∑ k : Fin u, mPFinite p u a ⟨i, hi⟩ k * (qLev k.val : ℝ) = _
    have hpart : ∀ k : Fin u,
        mPFinite p u a ⟨i, hi⟩ k * (qLev k.val : ℝ) =
          (if k = ⟨i, hi⟩ then (∑ j ∈ Finset.range (a - i), wP p j) * (qLev i : ℝ) else 0) -
          (if i < k.val then wP p (k.val - i) * (qLev k.val : ℝ) else 0) := by
      intro k
      unfold mPFinite
      rcases lt_trichotomy k.val i with hlt | heq | hgt
      · have h1 : k < ⟨i, hi⟩ := hlt
        have h2 : k ≠ ⟨i, hi⟩ := ne_of_lt h1
        have h3 : ¬ i < k.val := by omega
        simp [h1, h2, h3]
      · have hk : k = ⟨i, hi⟩ := Fin.ext heq
        subst hk
        simp
      · have h1 : ¬ k < ⟨i, hi⟩ := not_lt.mpr (le_of_lt hgt)
        have h2 : k ≠ ⟨i, hi⟩ := Fin.ne_of_gt hgt
        have h3 : ⟨i, hi⟩ ≠ k := Ne.symm h2
        simp [h1, h2, h3, hgt]
    simp_rw [hpart]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun k : Fin u => k.val - i) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Ico]
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨⟨i + j, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      show i < i + j; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [show i + (k.val - i) = k.val by omega]
  rw [hmv]
  -- Drop `j = 0` from `range (a - i)` (since `wP p 0 = 0`) and extend `Ico 1 (u - i)` to `Ico 1 (a
  -- - i)` (since `qLev (i + j) = 0` for `i + j >= u`)
  have hrange_eq : ∑ j ∈ Finset.range (a - i), wP p j = ∑ j ∈ Finset.Ico 1 (a - i), wP p j := by
    have h0 : 0 ∈ Finset.range (a - i) := Finset.mem_range.mpr (by omega)
    have hIco : Finset.Ico 1 (a - i) = (Finset.range (a - i)).erase 0 := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
    rw [hIco, ← Finset.add_sum_erase _ _ h0]
    simp [wP]
  have hext_eq :
      ∑ j ∈ Finset.Ico 1 (u - i), wP p j * (qLev (i + j) : ℝ) =
        ∑ j ∈ Finset.Ico 1 (a - i), wP p j * (qLev (i + j) : ℝ) := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) ?_
    intro j hj1 hj2
    rw [Finset.mem_Ico] at hj1 hj2
    have hge : u ≤ i + j := by omega
    rw [hsupp (i + j) hge, Nat.cast_zero, mul_zero]
  rw [hrange_eq, hext_eq, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  unfold wP
  have hexp : a - i = (a - 1 - i - j) + (j + 1) := by omega
  rw [hexp, pow_add]
  have hpow_ne : (p : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hp_ne
  field_simp [hpow_ne]

/-- **Corollary Bridging to `PadicPrimeOptimum.B_p_finite_lp_lower_bound`:**
If a schedule `qLev` (supported on `< u`) has normalized total equation weight `>= 1` and
bounded precision loss `-valEt0 <= 2 * p^(a - i) * B` at every active level `i < u`,
then `bPFinite p u a <= B`. -/
theorem valEt0_bridge_B_p_finite {p u a : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (ha : u + 1 ≤ a)
    (qLev : ℕ → ℕ) (hsupp : ∀ k, u ≤ k → qLev k = 0) (B : ℝ)
    (hB : ∀ t ∈ (gridS p a).erase 0, intVal p t < u →
      -(valEt0 p a qLev t : ℝ) ≤ 2 * ((p : ℝ) ^ (a - intVal p t)) * B)
    (hsum : 1 ≤ ∑ i : Fin u, cVec p u i * (qLev i.val : ℝ)) :
    bPFinite p u a ≤ B := by
  refine B_p_finite_lp_lower_bound hp.two_le hu ha B (fun i : Fin u => (qLev i.val : ℝ)) ?_ hsum
  intro i
  -- Exhibit a grid node `t = p^i` with `intVal p t = i`
  have ht_mem : ((p ^ i.val : ℕ) : ℤ) ∈ (gridS p a).erase 0 := by
    rw [Finset.mem_erase, mem_gridS_iff]
    refine ⟨Int.ofNat_ne_zero.mpr (pow_ne_zero _ hp.ne_zero), ?_, ?_⟩
    · have : (0 : ℤ) ≤ ((p ^ i.val : ℕ) : ℤ) := Int.natCast_nonneg _
      have : (0 : ℤ) ≤ (p ^ a : ℤ) := by positivity
      omega
    · exact_mod_cast Nat.pow_lt_pow_right hp.one_lt (by omega : i.val < a)
  have hti : intVal p ((p ^ i.val : ℕ) : ℤ) = i.val := by
    unfold intVal
    rw [Int.natAbs_natCast, hp.factorization_pow, Finsupp.single_eq_same]
  have hbr := valEt0_bridge_M_p_finite hp ha qLev hsupp ht_mem (by rw [hti]; exact i.isLt)
  have hle := hB ((p ^ i.val : ℕ) : ℤ) ht_mem (by rw [hti]; exact i.isLt)
  simp only [hti] at hbr hle
  have hnn : (0 : ℝ) ≤ ((a - i.val : ℕ) : ℝ) * (qLev i.val : ℝ) := by positivity
  have hpos : (0 : ℝ) < 2 * (p : ℝ) ^ (a - i.val) := by
    have : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    positivity
  have hmul : 2 * (p : ℝ) ^ (a -
    i.val) * (mPFinite p u a *ᵥ (fun k : Fin u => (qLev k.val : ℝ))) i ≤
      2 * (p : ℝ) ^ (a - i.val) * B := by
    linarith
  exact le_of_mul_le_mul_left hmul hpos

/-! ### 4. OpenAI `[378]` Lemma D.5 (`p = 2` Linear Taper Bound and Modular Precision Control) -/

/-- Exact telescoping identity: `sum_{j=1}^N j^2 / 2^j = 6 - (N^2 + 4*N + 6) / 2^N <= 6`. -/
lemma sum_sq_div_two_pow_le_six (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) ^ 2) / (2 : ℝ) ^ j ≤ 6 := by
  have hexact :
      ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) ^ 2) / (2 : ℝ) ^ j =
        6 - ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) / (2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
      push_cast
      have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h2N]
      ring
  rw [hexact]
  have hnn : (0 : ℝ) ≤ ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) / (2 : ℝ) ^ N := by positivity
  linarith

/-- OpenAI `[378]` Lemma D.5 linear taper schedule `q_t = h * max(0, u - v_2(t))`. -/
@[expose] def openaiSchedule (h u k : ℕ) : ℕ :=
  if k < u then h * (u - k) else 0

/-- **OpenAI [378] Eq. (D.10) Lower Bound (`p = 2`):**
Under `q(k) = h * max(0, u - k)` (`u <= a`), for EVERY active node `t in S \ {0}` with
`i = v_2(t) < u`, `v_2(E_t(0)) >= -6 * h * D_t` where `D_t = 2^(a - i)`. -/
theorem valEt0_openai_p2_ge {a u h : ℕ} (hua : u ≤ a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < u) :
    -(6 * (h : ℤ) * (2 ^ (a - intVal 2 t) : ℤ)) ≤ valEt0 2 a (openaiSchedule h u) t := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  set i := intVal 2 t
  have hval := valEt0_eq_level_sum hp2 (openaiSchedule h u) ht
  change valEt0 2 a (openaiSchedule h u) t = _ at hval
  have hcast_goal : (-(6 * (h : ℤ) * (2 ^ (a - i) : ℤ)) : ℝ) ≤
    (valEt0 2 a (openaiSchedule h u) t : ℝ) := by
    have hval_r : (valEt0 2 a (openaiSchedule h u) t : ℝ) =
        (∑ j ∈ Finset.Ico 1 (a - i),
          (2 * (2 : ℝ) ^ (a - 1 - i - j)) * (j : ℝ) *
            ((openaiSchedule h u (i + j) : ℝ) - (openaiSchedule h u i : ℝ))) +
        ((a - i : ℕ) : ℝ) * ((openaiSchedule h u a : ℝ) - (openaiSchedule h u i : ℝ)) := by
      have h1 := congrArg (Int.cast : ℤ → ℝ) hval
      rw [h1]
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
        Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hval_r]
    -- Bound `q(i + j) - q(i) >= -h * j` for every `j >= 1`
    have hdiff_ge : ∀ j : ℕ, -((h : ℝ) * (j : ℝ)) ≤
        (openaiSchedule h u (i + j) : ℝ) - (openaiSchedule h u i : ℝ) := by
      intro j
      unfold openaiSchedule
      simp only [hi, ↓reduceIte]
      split_ifs with hij
      · have h1 : ((u - (i + j) : ℕ) : ℝ) = (u : ℝ) - (i : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hij), Nat.cast_add]; ring
        have h2 : ((u - i : ℕ) : ℝ) = (u : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hi)
        push_cast; rw [h1, h2]; ring_nf; linarith
      · have h2 : ((u - i : ℕ) : ℝ) = (u : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hi)
        have hle : (u : ℝ) - (i : ℝ) ≤ (j : ℝ) := by
          have : u ≤ i + j := by omega
          have : (u : ℝ) ≤ (i : ℝ) + (j : ℝ) := by exact_mod_cast this
          linarith
        push_cast; rw [h2]; nlinarith
    have hsum_ge :
        -((h : ℝ) * (2 : ℝ) ^ (a - i) * ∑ j ∈ Finset.Icc 1 (a - i), ((j : ℝ) ^ 2) / (2 : ℝ) ^ j) ≤
          (∑ j ∈ Finset.Ico 1 (a - i),
            (2 * (2 : ℝ) ^ (a - 1 - i - j)) * (j : ℝ) *
              ((openaiSchedule h u (i + j) : ℝ) - (openaiSchedule h u i : ℝ))) +
          ((a - i : ℕ) : ℝ) * ((openaiSchedule h u a : ℝ) - (openaiSchedule h u i : ℝ)) := by
      have hpos_ai : 1 ≤ a - i := by omega
      have hsplit_Icc : Finset.Icc 1 (a - i) = insert (a - i) (Finset.Ico 1 (a - i)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit_Icc, Finset.sum_insert (by simp)]
      have hterm_last :
          -((h : ℝ) * (2 : ℝ) ^ (a - i) * (((a - i : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (a - i))) ≤
            ((a - i : ℕ) : ℝ) * ((openaiSchedule h u a : ℝ) - (openaiSchedule h u i : ℝ)) := by
        have h2ne : (2 : ℝ) ^ (a - i) ≠ 0 := by positivity
        have hsimp : -((h : ℝ) * (2 : ℝ) ^ (a - i) * (((a - i : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (a - i))) =
            ((a - i : ℕ) : ℝ) * (-((h : ℝ) * ((a - i : ℕ) : ℝ))) := by
          field_simp [h2ne]
        rw [hsimp]
        have hd := hdiff_ge (a - i)
        rw [show i + (a - i) = a by omega] at hd
        exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      have hterm_rest :
          -((h : ℝ) * (2 : ℝ) ^ (a - i) * ∑ j ∈ Finset.Ico 1 (a - i), ((j : ℝ) ^ 2) / (2 : ℝ) ^ j) ≤
            ∑ j ∈ Finset.Ico 1 (a - i),
              (2 * (2 : ℝ) ^ (a - 1 - i - j)) * (j : ℝ) *
                ((openaiSchedule h u (i + j) : ℝ) - (openaiSchedule h u i : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hexp : a - i = (a - 1 - i - j) + (j + 1) := by omega
        have hpow_eq : (2 : ℝ) ^ (a - i) / (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (a - 1 - i - j) := by
          rw [hexp, pow_add, pow_succ]
          have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2j]
        have hsimp :
            -((h : ℝ) * (2 : ℝ) ^ (a - i) * ((j : ℝ) ^ 2 / (2 : ℝ) ^ j)) =
              (2 * (2 : ℝ) ^ (a - 1 - i - j)) * (j : ℝ) * (-((h : ℝ) * (j : ℝ))) := by
          have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          rw [← hpow_eq]
          field_simp [h2j]
        rw [hsimp]
        exact mul_le_mul_of_nonneg_left (hdiff_ge j) (by positivity)
      linarith
    have h6 := sum_sq_div_two_pow_le_six (a - i)
    have hmul6 :
        -((h : ℝ) * (2 : ℝ) ^ (a - i) * 6) ≤
          -((h : ℝ) * (2 : ℝ) ^ (a - i) * ∑ j ∈ Finset.Icc 1 (a -
            i), ((j : ℝ) ^ 2) / (2 : ℝ) ^ j) := by
      have hnn : (0 : ℝ) ≤ (h : ℝ) * (2 : ℝ) ^ (a - i) := by positivity
      nlinarith
    have hlhs_eq : (-(6 * (h : ℤ) * (2 ^ (a - i) : ℤ)) : ℝ) =
      -((h : ℝ) * (2 : ℝ) ^ (a - i) * 6) := by
      push_cast; ring
    rw [hlhs_eq]
    exact le_trans hmul6 hsum_ge
  exact_mod_cast hcast_goal

/-- Total multiplicity check of OpenAI `[378]` Lemma D.5:
for `1 <= u <= a`, `1 <= M`, and `h = (3*M + u - 1) / u`,
`M * (2 * 2^a - 1) < sum_{t in S \ {0}} q_t`. -/
theorem total_mult_openai_gt {a u M : ℕ} (hu : 1 ≤ u) (hua : u ≤ a) (hM : 1 ≤ M) :
    let h := (3 * M + u - 1) / u
    M * (2 * 2 ^ a - 1) < ∑ t ∈ (gridS 2 a).erase 0, openaiSchedule h u (intVal 2 t) := by
  intro h
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hodd_sub : ((gridS 2 a).erase 0).filter (fun t => intVal 2 t = 0) ⊆ (gridS 2 a).erase 0 :=
    Finset.filter_subset _ _
  have hcard_odd : (((gridS 2 a).erase 0).filter (fun t => intVal 2 t = 0)).card = 2 ^ a := by
    have heq :
        ((gridS 2 a).erase 0).filter (fun t => intVal 2 t = 0) =
          ((gridS 2 a).erase 0).filter (fun t => intVal 2 (0 - t) = 0) := by
      ext t; simp [intVal_neg]
    rw [heq, card_gridS_erase_val_eq hp2 (zero_mem_gridS hp2 a) 0]
    have ha1 : 0 < a := by omega
    simp only [ha1, ↓reduceIte, show 2 - 1 = 1 by norm_num, mul_one, Nat.sub_zero]
    rw [← pow_succ', show a - 1 + 1 = a by omega]
  have hsum_ge : 2 ^ a * (h * u) ≤ ∑ t ∈ (gridS 2 a).erase 0, openaiSchedule h u (intVal 2 t) := by
    calc 2 ^ a * (h * u)
        = ∑ _t ∈ ((gridS 2 a).erase 0).filter (fun t => intVal 2 t = 0), h * u := by
          rw [Finset.sum_const, hcard_odd, smul_eq_mul]
      _ = ∑ t ∈ ((gridS 2 a).erase 0).filter (fun t => intVal 2 t = 0),
            openaiSchedule h u (intVal 2 t) := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have hv := (Finset.mem_filter.mp ht).2
          have hu0 : 0 < u := by omega
          simp [openaiSchedule, hv, hu0]
      _ ≤ ∑ t ∈ (gridS 2 a).erase 0, openaiSchedule h u (intVal 2 t) :=
          Finset.sum_le_sum_of_subset hodd_sub
  have hhu : 3 * M ≤ h * u := by
    have h1 := Nat.div_add_mod (3 * M + u - 1) u
    have h2 := Nat.mod_lt (3 * M + u - 1) (by omega : 0 < u)
    change u * h + (3 * M + u - 1) % u = 3 * M + u - 1 at h1
    rw [mul_comm] at h1
    omega
  have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h1 : M * (2 * 2 ^ a - 1) < 2 ^ a * (3 * M) := by
    zify [show 1 ≤ 2 * 2 ^ a by omega]
    nlinarith
  have h2 : 2 ^ a * (3 * M) ≤ 2 ^ a * (h * u) := Nat.mul_le_mul_left _ hhu
  omega

/-- Helper: `E_t(0)` times `p^K` lies in `Z_(p)` whenever `K + valEt0 >= 0`. -/
lemma p_pow_mul_EPoly_eval_zero_mem_ZLoc (p a : ℕ) [hp : Fact p.Prime] (qLev : ℕ → ℕ)
    {t : ℤ} (_ht : t ∈ (gridS p a).erase 0) {K : ℕ}
    (hK : 0 ≤ (K : ℤ) + valEt0 p a qLev t) :
    ((p : ℚ) ^ K * (EPoly (K :=
      ℚ) ((gridS p a).erase 0) (fun r => qLev (intVal p r)) t).eval 0) ∈ ZLoc p := by
  set S0 := (gridS p a).erase 0
  have hprod_eval :
      (EPoly (K := ℚ) S0 (fun r => qLev (intVal p r)) t).eval 0 =
        ∏ r ∈ S0.erase t, ((-(r : ℚ)) / ((t - r : ℤ) : ℚ)) ^ (qLev (intVal p r)) := by
    unfold EPoly
    rw [eval_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    simp [div_eq_inv_mul]
  rw [hprod_eval]
  -- Factor every rational `(-r)/(t - r)` into `p^(v(r) - v(t - r)) * u_r` with `u_r in Z_(p)^*`
  have hfactor : ∀ r ∈ S0.erase t,
      ∃ u : ZLoc p,
        (-(r : ℚ)) / ((t - r : ℤ) : ℚ) =
          (p : ℚ) ^ ((intVal p r : ℤ) - (intVal p (t - r) : ℤ)) * u.1 := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hrt : t - r ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1)
    set vr := intVal p r
    set vtr := intVal p (t - r)
    set ur : ℤ := (-r) / (p : ℤ) ^ vr
    set utr : ℤ := (t - r) / (p : ℤ) ^ vtr
    have hur_mul : (p : ℤ) ^ vr * ur = -r :=
      Int.mul_ediv_cancel' (dvd_neg.mpr (pow_intVal_dvd_int p r))
    have hutr_mul : (p : ℤ) ^ vtr * utr = t - r :=
      Int.mul_ediv_cancel' (pow_intVal_dvd_int p (t - r))
    have hutr_not : ¬ ((p : ℤ) ∣ utr) := by
      rintro ⟨w, hw⟩
      have hdvd : ((p : ℤ) ^ (vtr + 1)) ∣ (t - r) := by
        refine ⟨w, ?_⟩
        calc t - r = (p : ℤ) ^ vtr * utr := hutr_mul.symm
          _ = (p : ℤ) ^ vtr * ((p : ℤ) * w) := by rw [hw]
          _ = (p : ℤ) ^ (vtr + 1) * w := by rw [pow_succ]; ring
      have hcontra := (pow_dvd_int_iff_le_intVal hp.out hrt (vtr + 1)).mp hdvd
      omega
    have hutr_zloc : ¬ ((p : ZLoc p) ∣ (utr : ZLoc p)) := by
      intro h
      have h1 : ((p : ZLoc p) ^ 1 ∣ (utr : ZLoc p)) := by simpa using h
      exact hutr_not (by simpa using (ZLoc.pow_dvd_iff p 1 (utr : ZLoc p)).mp h1)
    obtain ⟨invu, hinvu⟩ := isUnit_iff_exists_inv.mp (ZLoc.isUnit_of_not_dvd p hutr_zloc)
    have hutr_ne : (utr : ℚ) ≠ 0 := by
      intro h0; have : utr = 0 := by exact_mod_cast h0
      exact hutr_not (by rw [this]; exact dvd_zero _)
    have hinv_eq : (utr : ℚ)⁻¹ = invu.1 := by
      have hmul : (utr : ℚ) * invu.1 = 1 := by
        have := congrArg Subtype.val hinvu
        simpa using this
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    refine ⟨(ur : ZLoc p) * invu, ?_⟩
    have hr_q : -(r : ℚ) = (p : ℚ) ^ vr * (ur : ℚ) := by
      have : (((p : ℤ) ^ vr * ur : ℤ) : ℚ) = ((-r : ℤ) : ℚ) := by exact_mod_cast hur_mul
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg] at this
      exact this.symm
    have htr_q : ((t - r : ℤ) : ℚ) = (p : ℚ) ^ vtr * (utr : ℚ) := by
      have : (((p : ℤ) ^ vtr * utr : ℤ) : ℚ) = ((t - r : ℤ) : ℚ) := by exact_mod_cast hutr_mul
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
      exact this.symm
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    change -(r : ℚ) / ((t - r : ℤ) : ℚ) = (p : ℚ) ^ ((vr : ℤ) - (vtr : ℤ)) * ((ur : ℚ) * invu.1)
    rw [hr_q, htr_q, ← hinv_eq, zpow_sub₀ hp_ne, zpow_natCast, zpow_natCast]
    field_simp [hp_ne, hutr_ne]
  classical
  choose u hu using hfactor
  have hprod_split :
      ∏ r ∈ S0.erase t, ((-(r : ℚ)) / ((t - r : ℤ) : ℚ)) ^ (qLev (intVal p r)) =
        (p : ℚ) ^ (valEt0 p a qLev t) *
          ∏ r ∈ S0.erase t,
            (if hr : r ∈ S0.erase t then (u r hr).1 else 1) ^ (qLev (intVal p r)) := by
    have hrew : ∀ r ∈ S0.erase t,
        ((-(r : ℚ)) / ((t - r : ℤ) : ℚ)) ^ (qLev (intVal p r)) =
          (p : ℚ) ^ ((qLev (intVal p r) : ℤ) * ((intVal p r : ℤ) - (intVal p (t - r) : ℤ))) *
            (if hr : r ∈ S0.erase t then (u r hr).1 else 1) ^ (qLev (intVal p r)) := by
      intro r hr
      rw [hu r hr, mul_pow, dite_eq_left hr]
      congr 1
      rw [← zpow_natCast ((p : ℚ) ^ _), ← zpow_mul, mul_comm]
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib]
    congr 1
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hzpow_prod : ∀ (s : Finset ℤ) (f : ℤ → ℤ),
        ∏ r ∈ s, (p : ℚ) ^ f r = (p : ℚ) ^ (∑ r ∈ s, f r) := by
      intro s f
      refine Finset.induction_on s (by simp) ?_
      intro x s hx ih
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hp_ne]
    unfold valEt0
    exact hzpow_prod (S0.erase t) _
  rw [hprod_split, ← mul_assoc]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hcomb_pow : (p : ℚ) ^ K * (p : ℚ) ^ (valEt0 p a qLev t) =
      (p : ℚ) ^ ((K : ℤ) + valEt0 p a qLev t).toNat := by
    rw [← zpow_natCast (p : ℚ) K, ← zpow_add₀ hp_ne, ← zpow_natCast, Int.toNat_of_nonneg hK]
  rw [hcomb_pow]
  have hp_mem : (p : ℚ) ∈ ZLoc p := by simp
  refine (ZLoc p).mul_mem ((ZLoc p).pow_mem hp_mem _) ?_
  refine (ZLoc p).prod_mem (fun r hr => ?_)
  rw [dite_eq_left hr]
  exact (ZLoc p).pow_mem (u r hr).2 _

/-- **OpenAI [378] Lemma D.5 (Tapered Hermite Modular Precision Control over `O = Z_(2)[U]/(f)`):**
For `p = 2`, `1 <= u <= a`, `u <= M`, `h = (3*M + u - 1) / u`, `q_t = h * max(0, u - v_2(t))`,
`D_t = 2^(a - v_2(t))`, and `p_t = P + 8 * h * D_t + 8 * M * (a + 1)`:
If `G_t, G'_t : O[z]` agree modulo `2^(p_t)` at an active node `t` (`v_2(t) < u`), then their
Hermite contributions `E_t(0) * (G_t / E_t(t + 2^(a+1)*z))_{< q_t}(-t / 2^(a+1))` in `K = Q[U]/(f)`
differ by an element of `(2 : O)^P * O` (i.e., ZERO error modulo `2^P`!). -/
theorem taperedHermite_precision_d5 (D : UnramData 2) {a u M P : ℕ}
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ M)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < u)
    (G1 G2 : D.UnramDVR[X])
    (hdiff :
      let h := (3 * M + u - 1) / u
      let Dt := 2 ^ (a - intVal 2 t)
      let pt := P + 8 * h * Dt + 8 * M * (a + 1)
      C ((2 : D.UnramDVR) ^ pt) ∣ (G1 - G2)) :
    let h := (3 * M + u - 1) / u
    let q := fun r => openaiSchedule h u (intVal 2 r)
    let S0 := (gridS 2 a).erase 0
    let α := 2 ^ (a + 1)
    let term (G : D.UnramDVR[X]) : D.UnramField :=
      (EPoly (K := D.UnramField) S0 q t).eval 0 *
        (truncQuot (q t) (G.map D.dvrToField) (EShifted (K := D.UnramField) S0 q α t)).eval
          (-(t : D.UnramField) / (α : D.UnramField))
    ∃ err : D.UnramDVR, term G1 - term G2 = D.dvrToField ((2 : D.UnramDVR) ^ P * err) := by
  intro h q S0 α term
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set i := intVal 2 t
  set Dt := 2 ^ (a - i)
  set pt := P + 8 * h * Dt + 8 * M * (a + 1)
  have htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht).2
  -- Key parameter inequalities from OpenAI [378] Lemma D.5: `h <= 4*M/u`, `q t <= 4*M`
  have hh_le : h * u ≤ 4 * M := by
    have h1 : h * u ≤ 3 * M + u - 1 := Nat.div_mul_le_self (3 * M + u - 1) u
    omega
  have hqt_le : q t ≤ 4 * M := by
    change openaiSchedule h u i ≤ 4 * M
    unfold openaiSchedule
    have hi' : i < u := hi
    simp only [hi', ↓reduceIte]
    have hsub : u - i ≤ u := Nat.sub_le u i
    calc h * (u - i) ≤ h * u := Nat.mul_le_mul_left h hsub
      _ ≤ 4 * M := hh_le
  -- Lift `EShiftedZLoc` to `O[z]`
  let E_O : D.UnramDVR[X] := (EShiftedZLoc 2 a q t htS).map (AdjoinRoot.of D.fZLoc)
  have hE_map : E_O.map D.dvrToField = EShifted (K := D.UnramField) S0 q α t := by
    have hcomp : D.dvrToField.comp (AdjoinRoot.of D.fZLoc) =
        (AdjoinRoot.of D.fRat).comp (ZLoc 2).subtype := by
      ext x
      simp [UnramData.dvrToField]
    have h1 : E_O.map D.dvrToField =
      ((EShiftedZLoc 2 a q t htS).map (ZLoc 2).subtype).map (AdjoinRoot.of D.fRat) := by
      unfold E_O
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    rw [h1, EShiftedZLoc_map_eq 2 a q t htS]
    unfold EShifted EPoly
    rw [Polynomial.map_comp, Polynomial.map_prod]
    congr 1
    · refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, map_inv₀, map_intCast, map_intCast]
    · rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_intCast, map_natCast]
  -- Extract `Q_O` in `O[z]` with `C (2^pt) | (G1 - G2)` -> `truncQuot (q t) (G1 - G2) E_O = C
  -- (2^pt) * R_O`
  obtain ⟨W_O, hW⟩ := hdiff
  let R_O : D.UnramDVR[X] := truncQuot (q t) W_O E_O
  have hterm_diff :
      term G1 - term G2 =
        (EPoly (K := D.UnramField) S0 q t).eval 0 *
          (D.dvrToField ((2 : D.UnramDVR) ^ pt) *
            (R_O.map D.dvrToField).eval (-(t : D.UnramField) / (α : D.UnramField))) := by
    simp only [term, ← mul_sub, ← eval_sub, truncQuot_sub_left, ← Polynomial.map_sub, hW,
      Polynomial.map_mul, Polynomial.map_C]
    have hR : truncQuot (q t) (C (D.dvrToField ((2 : D.UnramDVR) ^ pt)) * W_O.map D.dvrToField)
        (EShifted (K := D.UnramField) S0 q α t) =
        C (D.dvrToField ((2 : D.UnramDVR) ^ pt)) * R_O.map D.dvrToField := by
      rw [← hE_map]
      unfold R_O
      rw [truncQuot_map]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      unfold truncQuot
      rw [coeff_truncPoly, coeff_C_mul, coeff_truncPoly, mul_assoc, coeff_C_mul]
      split_ifs <;> simp
    rw [hR, eval_mul, eval_C]
  -- Split `pt = P + K1 + K2` where `K1 = 6 * h * Dt` absorbs `E_t(0)` and `K2 = 4 * M * (a + 1)`
  -- absorbs `(-t / alpha)^j`
  have hK1_nn : 0 ≤ ((6 * h * Dt : ℕ) : ℤ) + valEt0 2 a (openaiSchedule h u) t := by
    have hle := valEt0_openai_p2_ge (h := h) hua ht hi
    change -(6 * (h : ℤ) * ((Dt : ℕ) : ℤ)) ≤ valEt0 2 a (openaiSchedule h u) t at hle
    push_cast
    linarith
  have hE_zloc :
      ((2 : ℚ) ^ (6 * h * Dt) * (EPoly (K := ℚ) S0 q t).eval 0) ∈ ZLoc 2 :=
    p_pow_mul_EPoly_eval_zero_mem_ZLoc 2 a (openaiSchedule h u) ht hK1_nn
  let eO : D.UnramDVR := AdjoinRoot.of D.fZLoc ⟨_, hE_zloc⟩
  have heO_eq : D.dvrToField eO =
      (2 : D.UnramField) ^ (6 * h * Dt) * (EPoly (K := D.UnramField) S0 q t).eval 0 := by
    change D.dvrToField (AdjoinRoot.of D.fZLoc ⟨_, hE_zloc⟩) = _
    have h1 : D.dvrToField (AdjoinRoot.of D.fZLoc ⟨_, hE_zloc⟩) =
        AdjoinRoot.of D.fRat ((2 : ℚ) ^ (6 * h * Dt) * (EPoly (K := ℚ) S0 q t).eval 0) := by
      simp [UnramData.dvrToField]
    rw [h1, map_mul, map_pow, map_ofNat]
    congr 1
    unfold EPoly
    rw [eval_prod, eval_prod, map_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    simp only [eval_pow, eval_mul, eval_C, eval_sub, eval_X, Polynomial.eval_intCast,
      zero_sub, map_pow, map_mul, map_inv₀, map_neg, map_intCast]
  -- Clear denominators in `(R_O.map dvrToField).eval (-t / alpha)` by multiplying by
  -- `2^(4*M*(a+1))`
  let K2 := 4 * M * (a + 1)
  let evalO : D.UnramDVR :=
    ∑ j ∈ Finset.range (q t),
      R_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))
  have hevalO_eq :
      D.dvrToField evalO =
        (2 : D.UnramField) ^ K2 *
          (R_O.map D.dvrToField).eval (-(t : D.UnramField) / (α : D.UnramField)) := by
    have hR_sum : R_O.map D.dvrToField =
        ∑ j ∈ Finset.range (q t), monomial j (D.dvrToField (R_O.coeff j)) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      rw [coeff_map, finsetSum_coeff]
      simp_rw [coeff_monomial]
      by_cases hn : n < q t
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hjn; simp [hjn]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · have hzero : R_O.coeff n = 0 := by
          unfold R_O truncQuot
          rw [coeff_truncPoly, ite_eq_right hn]
        rw [hzero, map_zero]
        symm
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        simp [show j ≠ n by omega]
    rw [hR_sum]
    change _ = (2 : D.UnramField) ^ K2 * evalRingHom _ (∑ j ∈ Finset.range (q t), _)
    rw [map_sum (evalRingHom _), Finset.mul_sum]
    unfold evalO
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hjle : j * (a + 1) ≤ K2 := by
      have : j ≤ 4 * M := by omega
      exact Nat.mul_le_mul_right (a + 1) this
    change D.dvrToField _ =
      (2 : D.UnramField) ^ K2 * (monomial j (D.dvrToField (R_O.coeff j))).eval _
    rw [eval_monomial]
    simp only [map_mul, map_pow, map_neg, map_intCast, map_ofNat]
    have h2ne : (2 : D.UnramField) ≠ 0 := by
      simpa using D.natCast_p_ne_zero_field
    have hα_eq : (α : D.UnramField) = (2 : D.UnramField) ^ (a + 1) := by
      simp [α]
    rw [hα_eq, div_pow, ← pow_mul, mul_comm (a + 1) j]
    have hpow : (2 : D.UnramField) ^ K2 =
        (2 : D.UnramField) ^ (K2 - j * (a + 1)) * (2 : D.UnramField) ^ (j * (a + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    have h2j : (2 : D.UnramField) ^ (j * (a + 1)) ≠ 0 := pow_ne_zero _ h2ne
    rw [hpow]
    field_simp [h2j]
  -- Combine `pt = P + 6*h*Dt + K2 + rem`!
  have hpt_ge : P + 6 * h * Dt + K2 ≤ pt := by
    simp only [pt, K2]
    nlinarith
  let rem := pt - (P + 6 * h * Dt + K2)
  refine ⟨(2 : D.UnramDVR) ^ rem * eO * evalO, ?_⟩
  rw [hterm_diff]
  simp only [map_mul, map_pow, map_ofNat, heO_eq, hevalO_eq]
  have hpow_pt : (2 : D.UnramField) ^ pt =
      (2 : D.UnramField) ^ P * (2 : D.UnramField) ^ rem *
        (2 : D.UnramField) ^ (6 * h * Dt) * (2 : D.UnramField) ^ K2 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow_pt]
  ring

/-! ### 5. Mission Epsilon's Residue-Dropping M-Matrix Breakdown Theorem -/

/-- Reduced-residue `p`-adic M-matrix `mDrop p k u` when retaining only `k` of the `p - 1`
nonzero residues modulo `p`: diagonal `1 / (p - 1)`, superdiagonal `-k * j / p^(j + 1)`. -/
noncomputable def mDrop (p k u : ℕ) : Matrix (Fin u) (Fin u) ℝ :=
  fun i r =>
    if r < i then 0
    else if i = r then 1 / ((p : ℝ) - 1)
    else -(((k : ℝ) * ((r.val - i.val : ℕ) : ℝ)) / (p : ℝ) ^ (r.val - i.val + 1))

/-- Normalized equation weight vector `cDrop(i) = k / p^(i + 1)` when retaining `k` residues. -/
noncomputable def cDrop (p k u : ℕ) (i : Fin u) : ℝ :=
  (k : ℝ) / (p : ℝ) ^ (i.val + 1)

theorem isUpperTriMMatrix_M_drop {p k u : ℕ} (hp : 2 ≤ p) :
    IsUpperTriMMatrix (mDrop p k u) where
  upper i j hij := by simp [mDrop, hij]
  diag_pos i := by
    simp only [mDrop, lt_irrefl, ↓reduceIte]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
    exact div_pos zero_lt_one (by linarith)
  off_nonpos i j hij := by
    simp only [mDrop, not_lt.mpr (le_of_lt hij), ne_of_lt hij, ↓reduceIte]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    exact neg_nonpos.mpr (by positivity)

/-- Strict diagonal dominance of `mDrop p k u`: every row sum is at least
`(p - 1 - k) / (p - 1)^2` (strictly positive whenever `k < p - 1`). -/
lemma M_drop_mulVec_ones_ge {p k u : ℕ} (hp : 3 ≤ p) (i : Fin u) :
    ((p : ℝ) - 1 - (k : ℝ)) / ((p : ℝ) - 1) ^ 2 ≤
      (mDrop p k u *ᵥ (fun _ : Fin u => (1 : ℝ))) i := by
  have hp2 : 2 ≤ p := by omega
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp2
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
  have hrow :
      (mDrop p k u *ᵥ (fun _ : Fin u => (1 : ℝ))) i =
        1 / ((p : ℝ) - 1) -
          ((k : ℝ) / ((p : ℝ) - 1)) * ∑ j ∈ Finset.range (u - i.val), wP p j := by
    change ∑ r : Fin u, mDrop p k u i r * 1 = _
    have hsplit :
        ∑ r : Fin u, mDrop p k u i r * 1 =
          1 / ((p : ℝ) - 1) -
            ∑ r ∈ Finset.univ.filter (fun r : Fin u => i < r),
              ((k : ℝ) * ((r.val - i.val : ℕ) : ℝ)) / (p : ℝ) ^ (r.val - i.val + 1) := by
      have hpart : ∀ r : Fin u,
          mDrop p k u i r * 1 =
            (if r = i then 1 / ((p : ℝ) - 1) else 0) -
            (if i < r then ((k : ℝ) * ((r.val - i.val : ℕ) : ℝ)) / (p : ℝ) ^ (r.val - i.val +
              1) else 0) := by
        intro r
        unfold mDrop
        rcases lt_trichotomy r i with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
        · simp
        · simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, ne_of_lt hgt, hgt]
      simp_rw [hpart]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
        Finset.sum_filter]
    rw [hsplit]
    congr 1
    have hbij :
        ∑ r ∈ Finset.univ.filter (fun r : Fin u => i < r),
            ((k : ℝ) * ((r.val - i.val : ℕ) : ℝ)) / (p : ℝ) ^ (r.val - i.val + 1) =
          ∑ j ∈ Finset.Ico 1 (u - i.val), ((k : ℝ) * (j : ℝ)) / (p : ℝ) ^ (j + 1) := by
      refine Finset.sum_nbij (fun r : Fin u => r.val - i.val) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have : i.val < r.val := hr
        simp only [Finset.mem_Ico]; omega
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        have h1 : i.val < r1.val := hr1
        have h2 : i.val < r2.val := hr2
        dsimp only at heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        refine ⟨⟨i.val + j, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.mk_lt_mk.mpr (by omega)
      · intro _ _; rfl
    rw [hbij, Finset.mul_sum]
    have h0 : 0 ∈ Finset.range (u - i.val) := Finset.mem_range.mpr (by omega)
    have hIco : Finset.Ico 1 (u - i.val) = (Finset.range (u - i.val)).erase 0 := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
    rw [hIco, ← Finset.add_sum_erase _ _ h0]
    simp only [wP, Nat.cast_zero, mul_zero, zero_div, zero_add]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp [hp1_ne]
  rw [hrow]
  have hsum_le : ∑ j ∈ Finset.range (u - i.val), wP p j ≤ 1 / ((p : ℝ) - 1) := by
    have hN : u - i.val = (u - i.val - 1) + 1 := by omega
    rw [hN, sum_w_p_range_eq hp2]
    have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (u - i.val - 1) := by positivity
    have h2 : (0 : ℝ) ≤ ((u - i.val - 1 : ℕ) : ℝ) / (p : ℝ) ^ (u - i.val - 1 + 1) := by positivity
    have h3 : (1 - 1 / (p : ℝ) ^ (u - i.val - 1)) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hp1_pos)
    linarith
  have hmul_le : ((k : ℝ) / ((p : ℝ) - 1)) * ∑ j ∈ Finset.range (u - i.val), wP p j ≤
      ((k : ℝ) / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hrew : 1 / ((p : ℝ) - 1) - ((k : ℝ) / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) =
      ((p : ℝ) - 1 - (k : ℝ)) / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hp1_ne]
  linarith

/-- **Mission Epsilon's Residue-Dropping M-Matrix Breakdown Theorem
(`residueDropping_lp_lower_bound`):**
Dropping even ONE nonzero residue modulo `p` (`1 <= k < p - 1`) makes the tapered Hermite LP
lower-bounded by the positive `u`-independent constant `(p - 1 - k) / (k * (p - 1)) = Omega(1)`,
completely destroying the `1 / u` tapering speedup. -/
theorem residueDropping_lp_lower_bound {p k u : ℕ} (hp : 3 ≤ p) (hk1 : 1 ≤ k) (hkp : k < p - 1)
    (B : ℝ) (α : Fin u → ℝ)
    (hMle : ∀ i : Fin u, (mDrop p k u *ᵥ α) i ≤ B)
    (hsum : 1 ≤ ∑ i : Fin u, cDrop p k u i * α i) :
    ((p : ℝ) - 1 - (k : ℝ)) / ((k : ℝ) * ((p : ℝ) - 1)) ≤ B := by
  have hp2 : 2 ≤ p := by omega
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp2
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hgap_pos : (0 : ℝ) < (p : ℝ) - 1 - (k : ℝ) := by
    have : (k : ℝ) < (p : ℝ) - 1 := by
      have : k + 1 < p := by omega
      have : (k : ℝ) + 1 < (p : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hM := isUpperTriMMatrix_M_drop (p := p) (k := k) (u := u) hp2
  have hB_nn : 0 ≤ B := by
    by_contra hneg
    have hB_lt : B < 0 := lt_of_not_ge hneg
    -- If `B < 0`, then `α = upperInv *ᵥ (mDrop *ᵥ α) <= 0`, contradicting `1 <= sum cDrop * α`
    have hα_nonpos : ∀ i : Fin u, α i ≤ 0 := by
      intro i
      have h1 : α i = ∑ r : Fin u, upperInv (mDrop p k u) i r * (mDrop p k u *ᵥ α) r := by
        have hid : upperInv (mDrop p k u) *ᵥ (mDrop p k u *ᵥ α) = α := by
          rw [Matrix.mulVec_mulVec, upperInv_mul_eq_one hM, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using (congrFun hid i).symm
      rw [h1]
      refine Finset.sum_nonpos (fun r _ => ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (upperInv_nonneg hM i r)
        (le_trans (hMle r) (le_of_lt hB_lt))
    have hsum_nonpos : ∑ i : Fin u, cDrop p k u i * α i ≤ 0 := by
      refine Finset.sum_nonpos (fun i _ => ?_)
      have hc_nn : 0 ≤ cDrop p k u i := by unfold cDrop; positivity
      exact mul_nonpos_of_nonneg_of_nonpos hc_nn (hα_nonpos i)
    linarith
  let C : ℝ := ((p : ℝ) - 1) ^ 2 / ((p : ℝ) - 1 - (k : ℝ))
  have hC_pos : 0 < C := div_pos (sq_pos_of_pos hp1_pos) hgap_pos
  -- Compare `mDrop *ᵥ α <= B * 1 <= mDrop *ᵥ (C * B * 1)`
  have hα_le : ∀ i : Fin u, α i ≤ C * B := by
    intro i
    let v : Fin u → ℝ := fun _ => C * B
    have hv_ge : ∀ r : Fin u, (mDrop p k u *ᵥ α) r ≤ (mDrop p k u *ᵥ v) r := by
      intro r
      have hmv_v : (mDrop p k u *ᵥ v) r = (C * B) * (mDrop p k u *ᵥ (fun _ => (1 : ℝ))) r := by
        simp only [v, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hmv_v]
      have hrow := M_drop_mulVec_ones_ge (k := k) (u := u) hp r
      have hCB_nn : 0 ≤ C * B := mul_nonneg (le_of_lt hC_pos) hB_nn
      have hprod : B ≤ (C * B) * (((p : ℝ) - 1 - (k : ℝ)) / ((p : ℝ) - 1) ^ 2) := by
        have heq : (C * B) * (((p : ℝ) - 1 - (k : ℝ)) / ((p : ℝ) - 1) ^ 2) = B := by
          simp only [C]
          field_simp [ne_of_gt hp1_pos, ne_of_gt hgap_pos]
        rw [heq]
      exact le_trans (hMle r) (le_trans hprod (mul_le_mul_of_nonneg_left hrow hCB_nn))
    have hsub_nn : 0 ≤ (v - α) i := by
      have hid : upperInv (mDrop p k u) *ᵥ (mDrop p k u *ᵥ (v - α)) = v - α := by
        rw [Matrix.mulVec_mulVec, upperInv_mul_eq_one hM, Matrix.one_mulVec]
      rw [← congrFun hid i]
      change 0 ≤ ∑ r : Fin u, upperInv (mDrop p k u) i r * (mDrop p k u *ᵥ (v - α)) r
      refine Finset.sum_nonneg (fun r _ => ?_)
      refine mul_nonneg (upperInv_nonneg hM i r) ?_
      rw [Matrix.mulVec_sub]
      exact sub_nonneg.mpr (hv_ge r)
    simp only [v, Pi.sub_apply] at hsub_nn
    linarith
  -- Sum `cDrop i * α i <= (sum cDrop) * (C * B) <= (k / (p - 1)) * C * B`
  have hsum_c : ∑ i : Fin u, cDrop p k u i ≤ (k : ℝ) / ((p : ℝ) - 1) := by
    have h1 : ∑ i : Fin u, cDrop p k u i = ((k : ℝ) / ((p : ℝ) - 1)) * ∑ i : Fin u, cVec p u i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold cDrop cVec
      field_simp [ne_of_gt hp1_pos]
    rw [h1, sum_c_vec_eq hp2]
    have hle1 : 1 - 1 / (p : ℝ) ^ u ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ u := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ (k : ℝ) / ((p : ℝ) - 1))
    linarith
  have hdot : 1 ≤ ((k : ℝ) / ((p : ℝ) - 1)) * (C * B) := by
    calc 1 ≤ ∑ i : Fin u, cDrop p k u i * α i := hsum
      _ ≤ ∑ i : Fin u, cDrop p k u i * (C * B) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact mul_le_mul_of_nonneg_left (hα_le i) (by unfold cDrop; positivity)
      _ = (∑ i : Fin u, cDrop p k u i) * (C * B) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((k : ℝ) / ((p : ℝ) - 1)) * (C * B) :=
          mul_le_mul_of_nonneg_right hsum_c (mul_nonneg (le_of_lt hC_pos) hB_nn)
  have hsimp : ((k : ℝ) / ((p : ℝ) - 1)) * (C * B) =
      (((k : ℝ) * ((p : ℝ) - 1)) / ((p : ℝ) - 1 - (k : ℝ))) * B := by
    simp only [C]
    field_simp [ne_of_gt hp1_pos, ne_of_gt hgap_pos]
  rw [hsimp] at hdot
  rw [div_le_iff₀ (mul_pos hk_pos hp1_pos)]
  have hmul := mul_le_mul_of_nonneg_left hdot (le_of_lt hgap_pos)
  have hcancel : ((p : ℝ) - 1 - (k : ℝ)) *
      ((((k : ℝ) * ((p : ℝ) - 1)) / ((p : ℝ) - 1 - (k : ℝ))) * B) =
      B * ((k : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hgap_pos]
  linarith

end Papers.unconditional_subexp_factoring.TaperedHermite
