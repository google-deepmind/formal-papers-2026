module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.DyadCert

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BucketCert: Pure-Kernel `Psi` Certifier & Step 4.4 Bucketed Abel Summation

Connects Theorems 4.2, 4.3, 4.4, and 4.5 into a complete pure-kernel DFR certification engine:
1. Pure-kernel `certifyPsi` / `certifyPsiChunks` + soundness combining Theorems 4.4 & 4.5 with
   cached `dLn2 prec`, `dLogPtWith`, and `dExpUpperDyad`.
2. Step 4.4 bucketed Abel summation `sum_weight_psi_le_abel` and pure-kernel certifier
   `abelEvalDyad` + master `S_n`-DFR certification theorems (worst-case & MDS uniform-message,
   with and without exact Radon-Nikodym rational overhead `rnNum / rnDen`).
-/

@[expose] public section

namespace Papers.hqc_dfr_lean

open scoped BigOperators

/-! ### Part 3: Pure-Kernel `certifyPsi` Combining Theorems 4.4 & 4.5 -/

/-- Upper bound for `c * x` given `I.mem x`. -/
def upperMulZ (c : ℤ) (I : DInt) : ℤ :=
  if 0 ≤ c then c * I.hi else c * I.lo

lemma upperMulZ_sound {c : ℤ} {I : DInt} {x : ℝ} (hI : I.mem x) :
    (c : ℝ) * x ≤ (upperMulZ c I : ℝ) / (2 : ℝ) ^ I.prec := by
  unfold upperMulZ
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have h1 := mul_le_mul_of_nonneg_left hI.2 hcR
    rw [Int.cast_mul, mul_div_assoc]
    exact h1
  · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    have h1 := mul_le_mul_of_nonpos_left hI.1 hcR
    rw [Int.cast_mul, mul_div_assoc]
    exact h1

/-- Pure-kernel dyadic `Psi` certifier: returns `some logHi` (`logHi <= 0`) such that
`psiBound n n1 m t ht (tauNum / 2) T <= Real.exp (logHi / 2^prec)`. -/
def certifyPsi (prec n n1 m t : ℕ) (coeffs : List ℕ) (T qBits qn rStar : ℕ) : Option ℤ :=
  let Nb := 128 * m
  let qd := 2 ^ qBits
  if n ≤ t * Nb || T == 0 || n ≤ T || qn == 0 || qd ≤ qn || n1 < t then none
  else
    let Nout := n - t * Nb
    let rn := qd - qn
    if rStar == 0 || Nout ≤ rStar ||
       (Nout - rStar + 1) * qn < rStar * rn ||
       (rStar + 1) * rn < (Nout - rStar) * qn then none
    else
      let E := homogEval qn rn coeffs
      if E == 0 then none
      else
        let cN1 := fastChoose n1 t
        let lC := dLogNat prec cN1
        let lNout := dLogNat prec Nout
        let lR := dLogNat prec rStar
        let lNR := dLogNat prec (Nout - rStar)
        let lN := dLogNat prec n
        let lT := dLogNat prec T
        let lNT := dLogNat prec (n - T)
        let lQn := dLogNat prec qn
        let lRn := dLogNat prec rn
        let lE := dLogNat prec E
        let l2 := dLn2 prec
        let halfNum := lNout.hi - lR.lo - lNR.lo - lN.lo + lT.hi + lNT.hi
        let stirlHalf := cdiv halfNum 2
        let p2 := pow2Z prec
        let robRem := cdiv p2 (12 * (Nout : ℤ)) + cdiv p2 (12 * (T : ℤ)) +
          cdiv p2 (12 * ((n - T : ℕ) : ℤ))
        let klMain := (T : ℤ) * lT.hi + ((n - T : ℕ) : ℤ) * lNT.hi - (n : ℤ) * lN.lo
        let qnTerm := upperMulZ ((t * 32 * m : ℤ) - (T : ℤ)) lQn
        let rnTerm := -(((n - T : ℕ) : ℤ) * lRn.lo)
        let l2Term := upperMulZ ((Nout * qBits : ℤ) - (t : ℤ)) l2
        let eTerm := (t : ℤ) * lE.hi
        let raw := lC.hi + stirlHalf + robRem + klMain + qnTerm + rnTerm + l2Term + eTerm
        some (Min.min 0 raw)

/-- **Master Soundness Theorem for Pure-Kernel `Psi` Certification (Theorems 4.4 + 4.5):** -/
theorem certifyPsi_sound {prec n n1 m t tauNum T qBits qn rStar : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ} {logHi : ℤ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs)
    (hcert : certifyPsi prec n n1 m t coeffs T qBits qn rStar = some logHi) :
    logHi ≤ 0 ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) T ≤ Real.exp ((logHi : ℝ) / (2 : ℝ) ^ prec) := by
  unfold certifyPsi at hcert
  dsimp only at hcert
  split_ifs at hcert with hbad1 hbad2 hbad3
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt]
    at hbad1 hbad2 hbad3
  obtain ⟨⟨⟨⟨⟨ht_lt, hT0⟩, hTn⟩, hqn0⟩, hqn_lt⟩, ht_n1⟩ := hbad1
  obtain ⟨⟨⟨hr0, hr_lt⟩, hmodeL⟩, hmodeR⟩ := hbad2
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT0
  have hqn_pos : 0 < qn := Nat.pos_of_ne_zero hqn0
  have hr_pos : 0 < rStar := Nat.pos_of_ne_zero hr0
  have hE_pos : 0 < homogEval qn (2 ^ qBits - qn) coeffs := Nat.pos_of_ne_zero hbad3
  simp only [Option.some.injEq] at hcert
  subst hcert
  refine ⟨min_le_left 0 _, ?_⟩
  set Nb := 128 * m
  set Nout := n - t * Nb
  set qd := 2 ^ qBits
  set rn := qd - qn
  set E := homogEval qn rn coeffs
  set S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := pow2R_pos prec
  set cN1 := fastChoose n1 t
  set lC := dLogNat prec cN1
  set lNout := dLogNat prec Nout
  set lR := dLogNat prec rStar
  set lNR := dLogNat prec (Nout - rStar)
  set lN := dLogNat prec n
  set lT := dLogNat prec T
  set lNT := dLogNat prec (n - T)
  set lQn := dLogNat prec qn
  set lRn := dLogNat prec rn
  set lE := dLogNat prec E
  set l2 := dLn2 prec
  set halfNum := lNout.hi - lR.lo - lNR.lo - lN.lo + lT.hi + lNT.hi
  set stirlHalf := cdiv halfNum 2
  set p2 := pow2Z prec
  set robRem := cdiv p2 (12 * (Nout : ℤ)) + cdiv p2 (12 * (T : ℤ)) +
    cdiv p2 (12 * ((n - T : ℕ) : ℤ))
  set klMain := (T : ℤ) * lT.hi + ((n - T : ℕ) : ℤ) * lNT.hi - (n : ℤ) * lN.lo
  set qnTerm := upperMulZ ((t * 32 * m : ℤ) - (T : ℤ)) lQn
  set rnTerm := -(((n - T : ℕ) : ℤ) * lRn.lo)
  set l2Term := upperMulZ ((Nout * qBits : ℤ) - (t : ℤ)) l2
  set eTerm := (t : ℤ) * lE.hi
  set raw := lC.hi + stirlHalf + robRem + klMain + qnTerm + rnTerm + l2Term + eTerm
  by_cases hraw : 0 ≤ raw
  · rw [min_eq_left hraw]
    simp only [Int.cast_zero, zero_div, Real.exp_zero]
    exact min_le_left 1 _
  · have hraw_lt : raw ≤ 0 := by omega
    rw [min_eq_right hraw_lt]
    -- Apply Theorem 4.4 and Theorem 4.5!
    set q : ℝ := (qn : ℝ) / (qd : ℝ)
    have hqd_pos : (0 : ℝ) < (qd : ℝ) := by positivity
    have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hqn_pos) hqd_pos
    have hq1 : q < 1 := (div_lt_one hqd_pos).mpr (by exact_mod_cast hqn_lt)
    have h1q : 1 - q = (rn : ℝ) / (qd : ℝ) := by
      dsimp only [q, rn]
      rw [Nat.cast_sub hqn_lt.le]
      field_simp [hqd_pos.ne']
    have h1q_pos : 0 < 1 - q := by linarith
    have hmode : ∀ r ≤ Nout, binomPMF Nout q r ≤ binomPMF Nout q rStar := by
      refine binom_mode_max hq0 hq1 hr_lt.le ?_ ?_
      · rw [h1q]
        dsimp only [q]
        rw [← mul_div_assoc, ← mul_div_assoc, ge_iff_le, div_le_div_iff_of_pos_right hqd_pos]
        exact_mod_cast hmodeL
      · rw [h1q]
        dsimp only [q]
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hqd_pos]
        exact_mod_cast hmodeR
    have ht44 := psiBlockExp_le_saddlepoint_pmax ht (by positivity : (0 : ℝ) ≤ (tauNum : ℝ) / 2)
      hTn.le hq0 hq1 hmode
    have hq_eq : q = (qn : ℝ) / (2 : ℝ) ^ qBits := by
      dsimp only [q, qd]; push_cast; rfl
    have heb : binomExp Nb q (fBlk m ((tauNum : ℝ) / 2)) ≤
        (qn : ℝ) ^ (32 * m) * (E : ℝ) / (2 * ((2 : ℝ) ^ qBits) ^ Nb) := by
      rw [hq_eq]
      exact binomExp_fBlk_le_homogEval hvalid hqn_lt
    set ebUp : ℝ := (qn : ℝ) ^ (32 * m) * (E : ℝ) / (2 * ((2 : ℝ) ^ qBits) ^ Nb)
    have hebUp_pos : 0 < ebUp := by
      dsimp only [ebUp]
      have h1 : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr hqn_pos
      have h2 : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE_pos
      positivity
    have heb_nn : 0 ≤ binomExp Nb q (fBlk m ((tauNum : ℝ) / 2)) := by
      unfold binomExp binomPMF
      refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (fBlk_nonneg (by positivity) b)
      positivity
    have hch_pos : (0 : ℝ) < (Nat.choose n1 t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht_n1)
    have hpmf1_pos : 0 < binomPMF Nout q rStar := by
      unfold binomPMF; have := Nat.choose_pos hr_lt.le; positivity
    have hpmf2_pos : 0 < binomPMF n q T := by
      unfold binomPMF; have := Nat.choose_pos hTn.le; positivity
    have hprod_pos :
        0 < (Nat.choose n1 t : ℝ) * (binomPMF Nout q rStar / binomPMF n q T) * ebUp ^ t :=
      mul_pos (mul_pos hch_pos (div_pos hpmf1_pos hpmf2_pos)) (pow_pos hebUp_pos t)
    have hpsi_le : psiBound n n1 m t ht ((tauNum : ℝ) / 2) T ≤
        (Nat.choose n1 t : ℝ) * (binomPMF Nout q rStar / binomPMF n q T) * ebUp ^ t := by
      refine (min_le_right 1 _).trans ?_
      have hpow_le : (binomExp Nb q (fBlk m ((tauNum : ℝ) / 2))) ^ t ≤ ebUp ^ t :=
        pow_le_pow_left₀ heb_nn heb t
      have hmul1 : (binomPMF Nout q rStar / binomPMF n q T) *
          (binomExp Nb q (fBlk m ((tauNum : ℝ) / 2))) ^ t ≤
          (binomPMF Nout q rStar / binomPMF n q T) * ebUp ^ t :=
        mul_le_mul_of_nonneg_left hpow_le (div_pos hpmf1_pos hpmf2_pos).le
      have h2 := mul_le_mul_of_nonneg_left (ht44.trans hmul1) hch_pos.le
      linarith
    refine hpsi_le.trans ?_
    rw [← Real.exp_log hprod_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (mul_pos hch_pos (div_pos hpmf1_pos hpmf2_pos)).ne' (pow_pos hebUp_pos t).ne',
      Real.log_mul hch_pos.ne' (div_pos hpmf1_pos hpmf2_pos).ne', Real.log_pow]
    -- Apply Theorem 4.5 (`robbins_binom_ratio_le`)!
    have ht45 := robbins_binom_ratio_le hr_pos hr_lt hT_pos hTn hq0 hq1
    -- Expand `log ebUp` and the KL terms in `ht45`
    have hNout_pos : 0 < Nout := by omega
    have hNR_pos : 0 < Nout - rStar := by omega
    have hn_pos : 0 < n := by omega
    have hNT_pos : 0 < n - T := by omega
    have hrn_pos : 0 < rn := by omega
    have hlog_qd : Real.log (qd : ℝ) = (qBits : ℝ) * Real.log 2 := by
      have : (qd : ℝ) = (2 : ℝ) ^ qBits := by dsimp only [qd]; push_cast; rfl
      rw [this, Real.log_pow]
    have hlog_q : Real.log q = Real.log (qn : ℝ) - (qBits : ℝ) * Real.log 2 := by
      dsimp only [q]
      rw [Real.log_div (Nat.cast_pos.mpr hqn_pos).ne' hqd_pos.ne', hlog_qd]
    have hlog_1q : Real.log (1 - q) = Real.log (rn : ℝ) - (qBits : ℝ) * Real.log 2 := by
      rw [h1q, Real.log_div (Nat.cast_pos.mpr hrn_pos).ne' hqd_pos.ne', hlog_qd]
    have hlog_ebUp : Real.log ebUp =
        ((32 * m : ℕ) : ℝ) * Real.log (qn : ℝ) + Real.log (E : ℝ) -
          (1 + (Nb : ℝ) * (qBits : ℝ)) * Real.log 2 := by
      dsimp only [ebUp]
      have h1 : (0 : ℝ) < (qn : ℝ) ^ (32 * m) := pow_pos (Nat.cast_pos.mpr hqn_pos) _
      have h2 : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE_pos
      have h3 : (0 : ℝ) < ((2 : ℝ) ^ qBits) ^ Nb := pow_pos (pow2R_pos qBits) Nb
      rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos (by norm_num : (0 : ℝ) < 2) h3).ne',
        Real.log_mul h1.ne' h2.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h3.ne',
        Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    have hkl_exp :
        (T : ℝ) * Real.log ((T : ℝ) / ((n : ℝ) * q)) +
        ((n - T : ℕ) : ℝ) * Real.log (((n - T : ℕ) : ℝ) / ((n : ℝ) * (1 - q))) =
        (T : ℝ) * Real.log (T : ℝ) + ((n - T : ℕ) : ℝ) * Real.log ((n - T : ℕ) : ℝ) -
          (n : ℝ) * Real.log (n : ℝ) - (T : ℝ) * Real.log (qn : ℝ) -
          ((n - T : ℕ) : ℝ) * Real.log (rn : ℝ) + (n : ℝ) * (qBits : ℝ) * Real.log 2 := by
      have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hNTR : (0 : ℝ) < ((n - T : ℕ) : ℝ) := Nat.cast_pos.mpr hNT_pos
      rw [Real.log_div hTR.ne' (mul_pos hnR hq0).ne', Real.log_mul hnR.ne' hq0.ne',
        Real.log_div hNTR.ne' (mul_pos hnR h1q_pos).ne', Real.log_mul hnR.ne' h1q_pos.ne',
        hlog_q, hlog_1q]
      have hsumT : (T : ℝ) + ((n - T : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sub hTn.le]; ring
      have h1 : (T : ℝ) * Real.log (n : ℝ) + ((n - T : ℕ) : ℝ) * Real.log (n : ℝ) =
          (n : ℝ) * Real.log (n : ℝ) := by rw [← add_mul, hsumT]
      have h2 : (T : ℝ) * ((qBits : ℝ) * Real.log 2) +
          ((n - T : ℕ) : ℝ) * ((qBits : ℝ) * Real.log 2) =
          (n : ℝ) * (qBits : ℝ) * Real.log 2 := by rw [← add_mul, hsumT]; ring
      linarith
    -- Now collect interval bounds for every single term!
    have hC_mem : lC.mem (Real.log (Nat.choose n1 t : ℝ)) := by
      have h := dLogNat_mem prec (Nat.choose_pos ht_n1)
      simpa [lC, cN1, fastChoose_eq] using h
    have hNout_mem := dLogNat_mem prec hNout_pos
    have hR_mem := dLogNat_mem prec hr_pos
    have hNR_mem := dLogNat_mem prec hNR_pos
    have hN_mem := dLogNat_mem prec hn_pos
    have hT_mem := dLogNat_mem prec hT_pos
    have hNT_mem := dLogNat_mem prec hNT_pos
    have hQn_mem := dLogNat_mem prec hqn_pos
    have hRn_mem := dLogNat_mem prec hrn_pos
    have hE_mem := dLogNat_mem prec hE_pos
    have h2_mem := dLn2_mem prec
    have hbC : Real.log (Nat.choose n1 t : ℝ) ≤ (lC.hi : ℝ) / S := by
      simpa [DInt.mem, lC] using hC_mem.2
    have hbHalf : (Real.log (Nout : ℝ) - Real.log (rStar : ℝ) - Real.log ((Nout - rStar : ℕ) : ℝ) -
        Real.log (n : ℝ) + Real.log (T : ℝ) + Real.log ((n - T : ℕ) : ℝ)) / 2 ≤
        (stirlHalf : ℝ) / S := by
      have h1 : Real.log (Nout : ℝ) ≤ (lNout.hi : ℝ) / S := by
        simpa [DInt.mem, lNout] using hNout_mem.2
      have h2 : (lR.lo : ℝ) / S ≤ Real.log (rStar : ℝ) := by simpa [DInt.mem, lR] using hR_mem.1
      have h3 : (lNR.lo : ℝ) / S ≤ Real.log ((Nout - rStar : ℕ) : ℝ) := by
        simpa [DInt.mem, lNR] using hNR_mem.1
      have h4 : (lN.lo : ℝ) / S ≤ Real.log (n : ℝ) := by simpa [DInt.mem, lN] using hN_mem.1
      have h5 : Real.log (T : ℝ) ≤ (lT.hi : ℝ) / S := by simpa [DInt.mem, lT] using hT_mem.2
      have h6 : Real.log ((n - T : ℕ) : ℝ) ≤ (lNT.hi : ℝ) / S := by
        simpa [DInt.mem, lNT] using hNT_mem.2
      have hcd := real_le_cdiv (a := halfNum) (by norm_num : (0 : ℤ) < 2)
      have hnum : (halfNum : ℝ) / S = (lNout.hi : ℝ) / S - (lR.lo : ℝ) / S - (lNR.lo : ℝ) / S -
          (lN.lo : ℝ) / S + (lT.hi : ℝ) / S + (lNT.hi : ℝ) / S := by
        dsimp only [halfNum]; push_cast; ring
      have hdiv2 : ((halfNum : ℝ) / 2) / S ≤ (stirlHalf : ℝ) / S := by
        have hcd' : (halfNum : ℝ) / (2 : ℝ) ≤ (stirlHalf : ℝ) := by simpa [stirlHalf] using hcd
        exact div_le_div_of_nonneg_right hcd' hS.le
      have hrew : (halfNum : ℝ) / S / 2 = (halfNum : ℝ) / 2 / S := by ring
      linarith
    have hbRob : 1 / (12 * (Nout : ℝ)) + 1 / (12 * (T : ℝ)) + 1 / (12 * ((n - T : ℕ) : ℝ)) ≤
        (robRem : ℝ) / S := by
      have hrob1 : ∀ (k : ℕ), 0 < k →
          1 / (12 * (k : ℝ)) ≤ ((cdiv p2 (12 * (k : ℤ)) : ℤ) : ℝ) / S := by
        intro k hk
        have hdZ : (0 : ℤ) < 12 * (k : ℤ) := by positivity
        have hcd := real_le_cdiv (a := p2) hdZ
        have heq : 1 / (12 * (k : ℝ)) = ((p2 : ℝ) / ((12 * (k : ℤ) : ℤ) : ℝ)) / S := by
          dsimp only [p2, S]; rw [pow2Z_eq_pow]; push_cast
          have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          field_simp [hS.ne', hkR]
        rw [heq]
        exact div_le_div_of_nonneg_right hcd hS.le
      have hr1 := hrob1 Nout hNout_pos
      have hr2 := hrob1 T hT_pos
      have hr3 := hrob1 (n - T) hNT_pos
      have hsumR : (robRem : ℝ) / S =
          ((cdiv p2 (12 * (Nout : ℤ)) : ℤ) : ℝ) / S +
          ((cdiv p2 (12 * (T : ℤ)) : ℤ) : ℝ) / S +
          ((cdiv p2 (12 * ((n - T : ℕ) : ℤ)) : ℤ) : ℝ) / S := by
        dsimp only [robRem]; push_cast; ring
      linarith
    have hbKl : (T : ℝ) * Real.log (T : ℝ) + ((n - T : ℕ) : ℝ) * Real.log ((n - T : ℕ) : ℝ) -
        (n : ℝ) * Real.log (n : ℝ) ≤ (klMain : ℝ) / S := by
      have h1 : Real.log (T : ℝ) ≤ (lT.hi : ℝ) / S := by simpa [DInt.mem, lT] using hT_mem.2
      have h2 : Real.log ((n - T : ℕ) : ℝ) ≤ (lNT.hi : ℝ) / S := by
        simpa [DInt.mem, lNT] using hNT_mem.2
      have h3 : (lN.lo : ℝ) / S ≤ Real.log (n : ℝ) := by simpa [DInt.mem, lN] using hN_mem.1
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)
      have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n - T))
      have hm3 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      have hrew : (klMain : ℝ) / S =
          (T : ℝ) * ((lT.hi : ℝ) / S) + ((n - T : ℕ) : ℝ) * ((lNT.hi : ℝ) / S) -
          (n : ℝ) * ((lN.lo : ℝ) / S) := by dsimp only [klMain]; push_cast; ring
      linarith
    have hbQn : ((((t * 32 * m : ℤ) - (T : ℤ) : ℤ) : ℝ)) * Real.log (qn : ℝ) ≤
        (qnTerm : ℝ) / S := by
      simpa [qnTerm, lQn] using upperMulZ_sound (c := (t * 32 * m : ℤ) - (T : ℤ)) hQn_mem
    have hbRn : -(((n - T : ℕ) : ℝ) * Real.log (rn : ℝ)) ≤ (rnTerm : ℝ) / S := by
      have h1 : (lRn.lo : ℝ) / S ≤ Real.log (rn : ℝ) := by simpa [DInt.mem, lRn] using hRn_mem.1
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n - T))
      have hrew : (rnTerm : ℝ) / S = -(((n - T : ℕ) : ℝ) * ((lRn.lo : ℝ) / S)) := by
        dsimp only [rnTerm]; push_cast; ring
      linarith
    have hbL2 : ((((Nout * qBits : ℤ) - (t : ℤ) : ℤ) : ℝ)) * Real.log 2 ≤ (l2Term : ℝ) / S := by
      simpa [l2Term, l2] using upperMulZ_sound (c := (Nout * qBits : ℤ) - (t : ℤ)) h2_mem
    have hbE : (t : ℝ) * Real.log (E : ℝ) ≤ (eTerm : ℝ) / S := by
      have h1 : Real.log (E : ℝ) ≤ (lE.hi : ℝ) / S := by simpa [DInt.mem, lE] using hE_mem.2
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)
      have hrew : (eTerm : ℝ) / S = (t : ℝ) * ((lE.hi : ℝ) / S) := by
        dsimp only [eTerm]; push_cast; ring
      linarith
    have hraw_eq : (raw : ℝ) / S =
        (lC.hi : ℝ) / S + (stirlHalf : ℝ) / S + (robRem : ℝ) / S + (klMain : ℝ) / S +
        (qnTerm : ℝ) / S + (rnTerm : ℝ) / S + (l2Term : ℝ) / S + (eTerm : ℝ) / S := by
      dsimp only [raw]; push_cast; ring
    have hNout_cast : (Nout : ℝ) = (n : ℝ) - (t : ℝ) * (Nb : ℝ) := by
      dsimp only [Nout]; rw [Nat.cast_sub ht_lt.le, Nat.cast_mul]
    have hcoeff_qn : ((((t * 32 * m : ℤ) - (T : ℤ) : ℤ) : ℝ)) =
        (t : ℝ) * ((32 * m : ℕ) : ℝ) - (T : ℝ) := by push_cast; ring
    have hcoeff_l2 : ((((Nout * qBits : ℤ) - (t : ℤ) : ℤ) : ℝ)) =
        (n : ℝ) * (qBits : ℝ) - (t : ℝ) * (1 + (Nb : ℝ) * (qBits : ℝ)) := by
      push_cast; rw [hNout_cast]; ring
    rw [hcoeff_qn] at hbQn
    rw [hcoeff_l2] at hbL2
    rw [hlog_ebUp, hraw_eq]
    linarith [ht45, hkl_exp]

/-! ### Part 4: Step 4.4 Bucketed Abel Summation & Master Pure-Kernel Certification -/

/-- Exact tail probability decomposition for `snWalkTailProb`. -/
lemma snWalkTailProb_eq_sum_weightProb {n w we s a : ℕ} :
    snWalkTailProb n w we s a =
      ∑ T ∈ Finset.Ico a (n + 1), snWalkWeightProb n w we s T := by
  unfold snWalkTailProb
  rw [snWalkExp_eq_weight_decomp]
  have hterm : ∀ T ∈ Finset.range (n + 1),
      snWalkWeightProb n w we s T *
        unifSphereExp n T (fun z => if a ≤ hammingWeight z then (1 : ℝ) else 0) =
      if a ≤ T then snWalkWeightProb n w we s T else 0 := by
    intro T hT
    have hTle : T ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
    have hunif : unifSphereExp n T (fun z => if a ≤ hammingWeight z then (1 : ℝ) else 0) =
        if a ≤ T then 1 else 0 := by
      unfold unifSphereExp
      have hconst : ∀ z ∈ weightSphere n T,
          (if a ≤ hammingWeight z then (1 : ℝ) else 0) = if a ≤ T then 1 else 0 := fun z hz => by
        rw [(Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, weightSphere_card, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Nat.choose n T : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hTle)
      exact mul_div_cancel_left₀ _ hpos.ne'
    rw [hunif]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- Real-valued Abel summation accumulator over a bucket list. -/
noncomputable def abelEvalReal (prev p : ℝ) : List (ℕ × ℝ × ℝ) → ℝ
  | [] => (1 - prev) * p
  | (_, pNext, psiCur) :: rest => (psiCur - prev) * p + abelEvalReal psiCur pNext rest

/-- **Step 4.4 Recursive Bucketed Abel Summation Lemma:**
Given breakpoints `aCur ≤ a_1 ≤ ... ≤ a_M ≤ n + 1`, nonnegative weights `wProb`,
monotone upper bounds `psiPrev ≤ psi_0 ≤ ... ≤ psi_{M-1} ≤ 1` with `psi T ≤ psi_k` on each bin,
and tail upper bounds `p_k ≥ ∑_{T ≥ a_k} wProb T`:
```
∑_{T ∈ Ico aCur (n+1)} wProb T * (psi T - psiPrev) ≤ abelEvalReal psiPrev pCur bs
```
Notice EVERY difference `psi_k - psi_{k-1} ≥ 0`, so we ONLY need upper bounds on `tailProb`! -/
theorem sum_ico_abel_le {n : ℕ} {wProb psi : ℕ → ℝ}
    (hw : ∀ T, 0 ≤ wProb T) (hpsi1 : ∀ T ≤ n, psi T ≤ 1) :
    ∀ (bs : List (ℕ × ℝ × ℝ)) (aCur : ℕ) (pCur psiPrev : ℝ),
      aCur ≤ n + 1 →
      (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤ pCur →
      psiPrev ≤ 1 →
      (∀ (aNext : ℕ) (pNext psiCur : ℝ) (rest : List (ℕ × ℝ × ℝ)),
        bs = (aNext, pNext, psiCur) :: rest →
          aCur ≤ aNext ∧ aNext ≤ n + 1 ∧ psiPrev ≤ psiCur ∧ psiCur ≤ 1 ∧
          (∀ T, aCur ≤ T → T < aNext → psi T ≤ psiCur) ∧
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T) ≤ pNext) →
      (∀ i (hi : i + 1 < bs.length),
        let b1 := bs[i]'(by omega)
        let b2 := bs[i + 1]'hi
        b1.1 ≤ b2.1 ∧ b2.1 ≤ n + 1 ∧ b1.2.2 ≤ b2.2.2 ∧ b2.2.2 ≤ 1 ∧
        (∀ T, b1.1 ≤ T → T < b2.1 → psi T ≤ b2.2.2) ∧
        (∑ T ∈ Finset.Ico b2.1 (n + 1), wProb T) ≤ b2.2.1) →
      ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - psiPrev) ≤
        abelEvalReal psiPrev pCur bs
  | [], aCur, pCur, psiPrev, _, hpCur, hprev1, _, _ => by
    unfold abelEvalReal
    calc
      ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - psiPrev)
          ≤ ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (1 - psiPrev) := by
            refine Finset.sum_le_sum fun T hT =>
              mul_le_mul_of_nonneg_left
                (by linarith [hpsi1 T (by have := (Finset.mem_Ico.mp hT).2; omega)]) (hw T)
      _ = (1 - psiPrev) * ∑ T ∈ Finset.Ico aCur (n + 1), wProb T := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ (1 - psiPrev) * pCur := mul_le_mul_of_nonneg_left hpCur (by linarith)
  | (aNext, pNext, psiCur) :: rest, aCur, pCur, psiPrev, _, hpCur, _, hhead, hchain => by
    obtain ⟨hca, han, hpc, hc1, hpsi_seg, hpNext⟩ := hhead aNext pNext psiCur rest rfl
    have hsplit : Finset.Ico aCur (n + 1) =
        Finset.Ico aCur aNext ∪ Finset.Ico aNext (n + 1) := by
      ext T; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico aCur aNext) (Finset.Ico aNext (n + 1)) := by
      rw [Finset.disjoint_left]; intro T hT
      simp only [Finset.mem_Ico] at hT ⊢; omega
    have hstep1 :
        ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - psiPrev) ≤
          (psiCur - psiPrev) * pCur +
            ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - psiCur) := by
      rw [hsplit, Finset.sum_union hdisj]
      have hleft : ∑ T ∈ Finset.Ico aCur aNext, wProb T * (psi T - psiPrev) ≤
          ∑ T ∈ Finset.Ico aCur aNext, wProb T * (psiCur - psiPrev) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTi := Finset.mem_Ico.mp hT
        exact mul_le_mul_of_nonneg_left (by linarith [hpsi_seg T hTi.1 hTi.2]) (hw T)
      have hright : ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - psiPrev) =
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psiCur - psiPrev)) +
          ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - psiCur) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      have hcomb :
          (∑ T ∈ Finset.Ico aCur aNext, wProb T * (psiCur - psiPrev)) +
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psiCur - psiPrev)) =
          (psiCur - psiPrev) * ∑ T ∈ Finset.Ico aCur (n + 1), wProb T := by
        rw [← Finset.sum_union hdisj, ← hsplit, ← Finset.sum_mul, mul_comm]
      have htail_le : (psiCur - psiPrev) * (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤
          (psiCur - psiPrev) * pCur :=
        mul_le_mul_of_nonneg_left hpCur (by linarith)
      linarith
    have hih := sum_ico_abel_le hw hpsi1 rest aNext pNext psiCur han hpNext hc1
      (by
        intro a2 p2 psi2 rest2 hrest
        subst hrest
        exact hchain 0 (by simp))
      (by
        intro i hi
        exact hchain (i + 1) (by simp only [List.length_cons]; omega))
    unfold abelEvalReal
    linarith

/-- A single bucket certification specification:
- `aNext`: upper threshold of this bucket (`[aCur, aNext)`), so `psi` is certified at `aNext - 1`,
  and the Hoeffding-Ehrenfest tail is certified at `aNext`!
- `thS, usRev`: Hoeffding-Ehrenfest certificate parameters for `Pr[wt(Z) >= aNext]`.
- `qBits, qn, rStar`: Robbins-tilt saddlepoint parameters for `psiBound ... (aNext - 1)`. -/
structure BucketSpec where
  /-- Upper weight threshold of this bucket (`[aCur, aNext)`). -/
  aNext : ℕ
  /-- Hoeffding-Ehrenfest tilt parameter `theta_S` (scaled by `2^prec`). -/
  thS : ℤ
  /-- Reversed schedule of Hoeffding-Ehrenfest step parameters `u_j`. -/
  usRev : List ℤ
  /-- Binary precision of the Robbins saddlepoint denominator `2^qBits`. -/
  qBits : ℕ
  /-- Numerator `qn` of the Robbins tilt probability `qn / 2^qBits`. -/
  qn : ℕ
  /-- Mode index `rStar` maximizing the outer binomial probability. -/
  rStar : ℕ

/-- Pure-kernel certified bucket result: `(aNext, pNextDyad, psiCurDyad)`. -/
def certOneBucket (prec n n1 m t w we steps : ℕ) (coeffs : List ℕ) (b : BucketSpec) :
    Option (ℕ × DyadQ × DyadQ) :=
  if b.aNext == 0 || n < b.aNext || b.usRev.length != steps then none
  else
    match certifyHeTail prec n w we b.aNext b.thS b.usRev,
          certifyPsi prec n n1 m t coeffs (b.aNext - 1) b.qBits b.qn b.rStar with
    | some heLog, some psiLog =>
      some (b.aNext, dyadRoundUp 80 (dExpUpperDyad prec heLog),
        dyadRoundUp 80 (dExpUpperDyad prec psiLog))
    | _, _ => none

/-- Pure-kernel Abel accumulator over a list of certified buckets.
Checks `aCur ≤ aNext ≤ n`, `psiPrev ≤ psiCur ≤ 1`, and returns the exact `DyadQ` upper bound! -/
def abelEvalDyad (n : ℕ) : ℕ → DyadQ → DyadQ → List (ℕ × DyadQ × DyadQ) → Option DyadQ
  | _, pCur, psiPrev, [] =>
    if dyadLe psiPrev dyadOne then
      some (dyadMul (dyadSub dyadOne psiPrev) pCur)
    else none
  | aCur, pCur, psiPrev, (aNext, pNext, psiCur) :: rest =>
    if aCur ≤ aNext && aNext ≤ n + 1 && dyadLe psiPrev psiCur && dyadLe psiCur dyadOne then
      match abelEvalDyad n aNext pNext psiCur rest with
      | none => none
      | some tailAcc =>
        some (dyadAdd (dyadMul (dyadSub psiCur psiPrev) pCur) tailAcc)
    else none

/-- Soundness of `abelEvalDyad`: connects `DyadQ` Abel sum directly to `sum_ico_abel_le`! -/
theorem abelEvalDyad_sound {n : ℕ} {wProb psi : ℕ → ℝ}
    (hw : ∀ T, 0 ≤ wProb T) (hpsi_mono : ∀ {T₁ T₂ : ℕ}, T₁ ≤ T₂ → T₂ ≤ n → psi T₁ ≤ psi T₂)
    (hpsi1 : ∀ T ≤ n, psi T ≤ 1) :
    ∀ (cbs : List (ℕ × DyadQ × DyadQ)) (aCur : ℕ) (pCur psiPrev res : DyadQ),
      aCur ≤ n + 1 →
      (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤ dyadEval pCur →
      (∀ c ∈ cbs, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
        (∑ T ∈ Finset.Ico c.1 (n + 1), wProb T) ≤ dyadEval c.2.1 ∧
        psi (c.1 - 1) ≤ dyadEval c.2.2) →
      abelEvalDyad n aCur pCur psiPrev cbs = some res →
      ∑ T ∈ Finset.Ico aCur (n + 1), wProb T * (psi T - dyadEval psiPrev) ≤ dyadEval res
  | [], aCur, pCur, psiPrev, res, _, hpCur, _, heval => by
    unfold abelEvalDyad at heval
    split_ifs at heval with hle
    simp only [Option.some.injEq] at heval
    subst heval
    have hprev1 : dyadEval psiPrev ≤ 1 := by simpa using dyadLe_sound hle
    have h1 := sum_ico_abel_le hw hpsi1 [] aCur (dyadEval pCur) (dyadEval psiPrev) (by omega)
      hpCur hprev1 (by intro _ _ _ _ hc; cases hc) (by intro _ hi; simp at hi)
    unfold abelEvalReal at h1
    rw [dyadEval_mul, dyadEval_sub hle, dyadEval_one]
    exact h1
  | (aNext, pNext, psiCur) :: rest, aCur, pCur, psiPrev, res, _, hpCur, hcerts, heval => by
    unfold abelEvalDyad at heval
    split_ifs at heval with hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hca, han⟩, hpc⟩, hc1⟩ := hchk
    cases hrec : abelEvalDyad n aNext pNext psiCur rest with
    | none => simp [hrec] at heval
    | some tailAcc =>
      simp only [hrec, Option.some.injEq] at heval
      subst heval
      obtain ⟨haNext_pos, _, hpNext, hpsi_top⟩ := hcerts (aNext, pNext, psiCur) (by simp)
      have hih := abelEvalDyad_sound hw hpsi_mono hpsi1 rest aNext pNext psiCur tailAcc han hpNext
        (fun c hc => hcerts c (List.mem_cons_of_mem _ hc)) hrec
      have hsplit : Finset.Ico aCur (n + 1) =
          Finset.Ico aCur aNext ∪ Finset.Ico aNext (n + 1) := by
        ext T; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico aCur aNext) (Finset.Ico aNext (n + 1)) := by
        rw [Finset.disjoint_left]; intro T hT
        simp only [Finset.mem_Ico] at hT ⊢; omega
      have hleft : ∑ T ∈ Finset.Ico aCur aNext, wProb T * (psi T - dyadEval psiPrev) ≤
          ∑ T ∈ Finset.Ico aCur aNext, wProb T * (dyadEval psiCur - dyadEval psiPrev) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTi := Finset.mem_Ico.mp hT
        have hle1 : psi T ≤ psi (aNext - 1) := hpsi_mono (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by linarith [hle1.trans hpsi_top]) (hw T)
      have hright : ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - dyadEval psiPrev) =
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (dyadEval psiCur - dyadEval psiPrev)) +
          ∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (psi T - dyadEval psiCur) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => by ring
      have hcomb :
          (∑ T ∈ Finset.Ico aCur aNext, wProb T * (dyadEval psiCur - dyadEval psiPrev)) +
          (∑ T ∈ Finset.Ico aNext (n + 1), wProb T * (dyadEval psiCur - dyadEval psiPrev)) =
          (dyadEval psiCur - dyadEval psiPrev) * ∑ T ∈ Finset.Ico aCur (n + 1), wProb T := by
        rw [← Finset.sum_union hdisj, ← hsplit, ← Finset.sum_mul, mul_comm]
      have hdiff_nn : 0 ≤ dyadEval psiCur - dyadEval psiPrev := sub_nonneg.mpr (dyadLe_sound hpc)
      have htail_le :
          (dyadEval psiCur - dyadEval psiPrev) * (∑ T ∈ Finset.Ico aCur (n + 1), wProb T) ≤
          (dyadEval psiCur - dyadEval psiPrev) * dyadEval pCur :=
        mul_le_mul_of_nonneg_left hpCur hdiff_nn
      rw [dyadEval_add, dyadEval_mul, dyadEval_sub hpc, hsplit, Finset.sum_union hdisj]
      linarith

/-- Soundness of `certOneBucket`: converts a single certified bucket into the exact hypothesis
required by `abelEvalDyad_sound`! -/
theorem certOneBucket_sound {prec n n1 m t w we steps tauNum : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ} {b : BucketSpec} {c : ℕ × DyadQ × DyadQ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs)
    (hcert : certOneBucket prec n n1 m t w we steps coeffs b = some c) :
    0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (c.1 - 1) ≤ dyadEval c.2.2 := by
  unfold certOneBucket at hcert
  split_ifs at hcert with hbad
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or, not_lt,
    not_ne_iff] at hbad
  obtain ⟨⟨ha0, han⟩, hlen⟩ := hbad
  cases hhe : certifyHeTail prec n w we b.aNext b.thS b.usRev with
  | none => simp [hhe] at hcert
  | some heLog =>
    cases hpsi : certifyPsi prec n n1 m t coeffs (b.aNext - 1) b.qBits b.qn b.rStar with
    | none => simp [hhe, hpsi] at hcert
    | some psiLog =>
      simp only [hhe, hpsi, Option.some.injEq] at hcert
      subst hcert
      obtain ⟨hhe0, hhe_bd⟩ := certifyHeTail_sound hhe
      obtain ⟨hpsi0, hpsi_bd⟩ := certifyPsi_sound (ht := ht) hvalid hpsi
      rw [hlen] at hhe_bd
      refine ⟨Nat.pos_of_ne_zero ha0, by omega, ?_, ?_⟩
      · rw [← snWalkTailProb_eq_sum_weightProb]
        exact hhe_bd.trans ((dExpUpperDyad_sound prec heLog hhe0).trans (dyadRoundUp_sound 80 _))
      · exact hpsi_bd.trans ((dExpUpperDyad_sound prec psiLog hpsi0).trans (dyadRoundUp_sound 80 _))

/-- Sum of `snWalkWeightProb` over all `T ∈ range (n + 1)` equals `1`. -/
lemma sum_snWalkWeightProb_eq_one {n w we s : ℕ} (hw : w ≤ n) (hwe : we ≤ n) :
    (∑ T ∈ Finset.Ico 0 (n + 1), snWalkWeightProb n w we s T) = 1 := by
  rw [← snWalkTailProb_eq_sum_weightProb]
  unfold snWalkTailProb
  have h1 : (fun z : Vec n => if 0 ≤ hammingWeight z then (1 : ℝ) else 0) = fun _ => 1 := by
    funext _; simp
  rw [h1]
  induction s with
  | zero => exact unifSphereExp_const hwe 1
  | succ s ih =>
    unfold snWalkExp
    simp_rw [unifSphereExp_const hw 1]
    exact ih

/-- **Master `S_n`-DFR Bucket Certification Theorem (Worst-Case Tie-Breaking):**
Given pre-certified buckets `cbs` (each proved individually via `certOneBucket_sound`!),
a single `abelEvalDyad` check certifies the exact `S_n`-model worst-case DFR! -/
theorem sn_dfr_worst_le_of_buckets {n n1 m delta w we steps : ℕ}
    (hm : Odd m) (hw : w ≤ n) (hwe : we ≤ n)
    (h : n1 * (128 * m) ≤ n) (ht : (delta + 1) * (128 * m) ≤ n)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg)
    {cbs : List (ℕ × DyadQ × DyadQ)} {res : DyadQ}
    (hcerts : ∀ c ∈ cbs, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m (delta + 1) ht 1 (c.1 - 1) ≤ dyadEval c.2.2)
    (heval : abelEvalDyad n 0 dyadOne dyadZero cbs = some res) :
    snWalkExp n w we steps
      (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank cw e then 1 else 0) ≤
      dyadEval res := by
  refine (snWalk_dfr_worst_le_sum_psi hm h ht tieRank cw).trans ?_
  have hrew :
      (∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we steps T * psiBound n n1 m (delta + 1) ht 1 T) =
      ∑ T ∈ Finset.Ico 0 (n + 1),
        snWalkWeightProb n w we steps T *
          (psiBound n n1 m (delta + 1) ht 1 T - dyadEval dyadZero) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun T _ => by simp
  rw [hrew]
  exact abelEvalDyad_sound
    (wProb := snWalkWeightProb n w we steps)
    (fun T => snWalkExp_nonneg steps (fun _ => by split_ifs <;> norm_num))
    (fun hle hTn => psiBound_mono (by norm_num) (by norm_num) hle hTn)
    (fun _ _ => min_le_left 1 _)
    cbs 0 dyadOne dyadZero res (Nat.zero_le _)
    (by rw [sum_snWalkWeightProb_eq_one hw hwe, dyadEval_one])
    hcerts heval

/-- **Master `S_n`-DFR Bucket Certification Theorem (MDS Uniform-Message Tie-Breaking):** -/
theorem sn_dfr_mds_le_of_buckets {n n1 k m delta w we steps : ℕ}
    (hm : Odd m) (hw : w ≤ n) (hwe : we ≤ n)
    (h : n1 * (128 * m) ≤ n) (hdk : delta + 1 ≤ k) (ht : (delta + 1) * (128 * m) ≤ n)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)} (hmds : IsMDSProjection enc)
    {cbs : List (ℕ × DyadQ × DyadQ)} {res : DyadQ}
    (hcerts : ∀ c ∈ cbs, 0 < c.1 ∧ c.1 ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico c.1 (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval c.2.1 ∧
      psiBound n n1 m (delta + 1) ht (1 / 2) (c.1 - 1) ≤ dyadEval c.2.2)
    (heval : abelEvalDyad n 0 dyadOne dyadZero cbs = some res) :
    (∑ msg : Fin k → RMBlockMsg,
      snWalkExp n w we steps
        (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
      (256 : ℝ) ^ k ≤ dyadEval res := by
  refine (snWalk_dfr_mds_le_sum_psi hm h hdk ht hinj hmds).trans ?_
  have hrew :
      (∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we steps T * psiBound n n1 m (delta + 1) ht (1 / 2) T) =
      ∑ T ∈ Finset.Ico 0 (n + 1),
        snWalkWeightProb n w we steps T *
          (psiBound n n1 m (delta + 1) ht (1 / 2) T - dyadEval dyadZero) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun T _ => by simp
  rw [hrew]
  exact abelEvalDyad_sound
    (wProb := snWalkWeightProb n w we steps)
    (fun T => snWalkExp_nonneg steps (fun _ => by split_ifs <;> norm_num))
    (fun hle hTn => psiBound_mono (by norm_num) (by norm_num) hle hTn)
    (fun _ _ => min_le_left 1 _)
    cbs 0 dyadOne dyadZero res (Nat.zero_le _)
    (by rw [sum_snWalkWeightProb_eq_one hw hwe, dyadEval_one])
    hcerts heval

/-- Separated bucket soundness lemma: shares a single `certifyHeTail` proof across BOTH
worst-case (`tauNum = 2`) and MDS uniform-message (`tauNum = 1`) certifications, and binds
explicit compact `DyadQ` literals `pNext` and `psiCur`! -/
theorem bucket_split_sound {prec n n1 m t w we steps tauNum aNext qBits qn rStar : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ} {thS heLog psiLog : ℤ} {usRev : List ℤ}
    {pNext psiCur : DyadQ}
    (ha0 : 0 < aNext) (han : aNext ≤ n) (hlen : usRev.length = steps)
    (hvalid : FBlkCoeffsValid m tauNum coeffs)
    (hhe : certifyHeTail prec n w we aNext thS usRev = some heLog)
    (hpsi : certifyPsi prec n n1 m t coeffs (aNext - 1) qBits qn rStar = some psiLog)
    (hp : dyadRoundUp 80 (dExpUpperDyad prec heLog) = pNext)
    (hpu : dyadRoundUp 80 (dExpUpperDyad prec psiLog) = psiCur) :
    0 < aNext ∧ aNext ≤ n + 1 ∧
      (∑ T ∈ Finset.Ico aNext (n + 1), snWalkWeightProb n w we steps T) ≤ dyadEval pNext ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (aNext - 1) ≤ dyadEval psiCur := by
  obtain ⟨hhe0, hhe_bd⟩ := certifyHeTail_sound hhe
  obtain ⟨hpsi0, hpsi_bd⟩ := certifyPsi_sound (ht := ht) hvalid hpsi
  rw [hlen] at hhe_bd
  refine ⟨ha0, by omega, ?_, ?_⟩
  · rw [← snWalkTailProb_eq_sum_weightProb, ← hp]
    exact hhe_bd.trans ((dExpUpperDyad_sound prec heLog hhe0).trans (dyadRoundUp_sound 80 _))
  · rw [← hpu]
    exact hpsi_bd.trans ((dExpUpperDyad_sound prec psiLog hpsi0).trans (dyadRoundUp_sound 80 _))

/-- Batch `Psi` certifier: builds `buildFBlkCoeffs m tauNum bSat` ONCE and certifies a list of
`(aNext, qBits, qn, rStar)` specs, returning the corresponding list of `(aNext, psiDyad)` pairs! -/
def certifyPsiBatchAux (prec n n1 m t : ℕ) (coeffs : List ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → Option (List (ℕ × DyadQ))
  | [] => some []
  | (aNext, qBits, qn, rStar) :: rest =>
    if aNext == 0 || n < aNext then none
    else
      match certifyPsi prec n n1 m t coeffs (aNext - 1) qBits qn rStar,
            certifyPsiBatchAux prec n n1 m t coeffs rest with
      | some psiLog, some restOut =>
        some ((aNext, dyadRoundUp 80 (dExpUpperDyad prec psiLog)) :: restOut)
      | _, _ => none

/-- Batch `Psi` certifier over a list of bucket specifications `(aNext, qBits, qn, rStar)`. -/
def certifyPsiBatch (prec n n1 m t tauNum bSat : ℕ)
    (specs : List (ℕ × ℕ × ℕ × ℕ)) : Option (List (ℕ × DyadQ)) :=
  let coeffs := buildFBlkCoeffs m tauNum bSat
  certifyPsiBatchAux prec n n1 m t coeffs specs

private lemma certifyPsiBatchAux_sound {prec n n1 m t tauNum : ℕ}
    {ht : t * (128 * m) ≤ n} {coeffs : List ℕ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs) :
    ∀ (specs : List (ℕ × ℕ × ℕ × ℕ)) (out : List (ℕ × DyadQ)),
      certifyPsiBatchAux prec n n1 m t coeffs specs = some out →
      ∀ p ∈ out, 0 < p.1 ∧ p.1 ≤ n ∧
        psiBound n n1 m t ht ((tauNum : ℝ) / 2) (p.1 - 1) ≤ dyadEval p.2
  | [], out, h => by
    unfold certifyPsiBatchAux at h
    simp only [Option.some.injEq] at h
    subst h
    intro _ hp; cases hp
  | (aNext, qBits, qn, rStar) :: rest, out, h => by
    unfold certifyPsiBatchAux at h
    split_ifs at h with hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad
    obtain ⟨ha0, han⟩ := hbad
    cases hpsi : certifyPsi prec n n1 m t coeffs (aNext - 1) qBits qn rStar with
    | none => simp [hpsi] at h
    | some psiLog =>
      cases hrest : certifyPsiBatchAux prec n n1 m t coeffs rest with
      | none => simp [hpsi, hrest] at h
      | some restOut =>
        simp only [hpsi, hrest, Option.some.injEq] at h
        subst h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · obtain ⟨hpsi0, hpsi_bd⟩ := certifyPsi_sound (ht := ht) hvalid hpsi
          exact ⟨Nat.pos_of_ne_zero ha0, han,
            hpsi_bd.trans ((dExpUpperDyad_sound prec psiLog hpsi0).trans (dyadRoundUp_sound 80 _))⟩
        · exact certifyPsiBatchAux_sound hvalid rest restOut hrest p hmem

theorem certifyPsiBatch_sound {prec n n1 m t tauNum bSat : ℕ}
    {ht : t * (128 * m) ≤ n} {specs : List (ℕ × ℕ × ℕ × ℕ)} {out : List (ℕ × DyadQ)}
    (hcert : certifyPsiBatch prec n n1 m t tauNum bSat specs = some out) :
    ∀ p ∈ out, 0 < p.1 ∧ p.1 ≤ n ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (p.1 - 1) ≤ dyadEval p.2 :=
  certifyPsiBatchAux_sound (buildFBlkCoeffs_valid m tauNum bSat) specs out hcert

/-- Concrete non-degenerate witness for `FBlkCoeffsValid`. -/
theorem fBlkCoeffsValid_witness : FBlkCoeffsValid 1 2 (buildFBlkCoeffs 1 2 60) :=
  buildFBlkCoeffs_valid 1 2 60


/-! ### Part 5: Fast Cached-`ln 2` Chunked `Psi` Certifier (Zero `set_option` Overhead) -/

/-- Cached-`ln 2` natural-number logarithm `dLogNatWith p ln2 m`. -/
def dLogNatWith (p : ℕ) (ln2 : DInt) (m : ℕ) : DInt :=
  dLogPtWith p ln2 (m <<< p)

lemma dLogNatWith_eq_dLogNat (p m : ℕ) : dLogNatWith p (dLn2 p) m = dLogNat p m := rfl

/-- Fast chunked `Psi` certifier reusing precomputed `l2 := dLn2 prec`, `lC`, `lNout`, `lN`, and
chunked `fBlk` coefficients `chunks` (eliminating redundant `dLn2` and `fastChoose` calls). -/
def certifyPsiFast (prec n n1 m t : ℕ) (l2 lC lNout lN : DInt)
    (chunks : List (List ℕ)) (T qBits qn rStar : ℕ) : Option ℤ :=
  let Nb := 128 * m
  let qd := 1 <<< qBits
  if n ≤ t * Nb || T == 0 || n ≤ T || qn == 0 || qd ≤ qn || n1 < t then none
  else
    let Nout := n - t * Nb
    let rn := qd - qn
    if rStar == 0 || Nout ≤ rStar ||
       (Nout - rStar + 1) * qn < rStar * rn ||
       (rStar + 1) * rn < (Nout - rStar) * qn then none
    else
      let E := homogEvalChunks qn rn chunks
      if E == 0 then none
      else
        let lR := dLogNatWith prec l2 rStar
        let lNR := dLogNatWith prec l2 (Nout - rStar)
        let lT := dLogNatWith prec l2 T
        let lNT := dLogNatWith prec l2 (n - T)
        let lQn := dLogNatWith prec l2 qn
        let lRn := dLogNatWith prec l2 rn
        let lE := dLogNatWith prec l2 E
        let halfNum := lNout.hi - lR.lo - lNR.lo - lN.lo + lT.hi + lNT.hi
        let stirlHalf := cdiv halfNum 2
        let p2 := pow2Z prec
        let robRem := cdiv p2 (12 * (Nout : ℤ)) + cdiv p2 (12 * (T : ℤ)) +
          cdiv p2 (12 * ((n - T : ℕ) : ℤ))
        let klMain := (T : ℤ) * lT.hi + ((n - T : ℕ) : ℤ) * lNT.hi - (n : ℤ) * lN.lo
        let qnTerm := upperMulZ ((t * 32 * m : ℤ) - (T : ℤ)) lQn
        let rnTerm := -(((n - T : ℕ) : ℤ) * lRn.lo)
        let l2Term := upperMulZ ((Nout * qBits : ℤ) - (t : ℤ)) l2
        let eTerm := (t : ℤ) * lE.hi
        let raw := lC.hi + stirlHalf + robRem + klMain + qnTerm + rnTerm + l2Term + eTerm
        some (Min.min 0 raw)

lemma certifyPsiFast_eq (prec n n1 m t : ℕ) (chunks : List (List ℕ)) (T qBits qn rStar : ℕ) :
    certifyPsiFast prec n n1 m t (dLn2 prec)
      (dLogNatWith prec (dLn2 prec) (fastChoose n1 t))
      (dLogNatWith prec (dLn2 prec) (n - t * (128 * m)))
      (dLogNatWith prec (dLn2 prec) n)
      chunks T qBits qn rStar =
      certifyPsi prec n n1 m t chunks.flatten T qBits qn rStar := by
  unfold certifyPsiFast certifyPsi
  simp only [Nat.shiftLeft_eq, one_mul, homogEvalChunks_eq, dLogNatWith_eq_dLogNat]

/-- Fast batch `Psi` certifier sharing `l2`, `lC`, `lNout`, `lN`, and chunked `coeffs`. -/
def certifyPsiBatchFastAux (prec n n1 m t : ℕ) (l2 lC lNout lN : DInt)
    (chunks : List (List ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ) → Option (List (ℕ × DyadQ))
  | [] => some []
  | (aNext, qBits, qn, rStar) :: rest =>
    if aNext == 0 || n < aNext then none
    else
      match certifyPsiFast prec n n1 m t l2 lC lNout lN chunks (aNext - 1) qBits qn rStar,
            certifyPsiBatchFastAux prec n n1 m t l2 lC lNout lN chunks rest with
      | some psiLog, some restOut =>
        some ((aNext, dyadRoundUp 80 (dExpUpperDyad prec psiLog)) :: restOut)
      | _, _ => none

/-- Fast cached-`ln 2` chunked batch `Psi` certifier over `(aNext, qBits, qn, rStar)` specs. -/
def certifyPsiBatchFast (prec n n1 m t tauNum bSat : ℕ)
    (specs : List (ℕ × ℕ × ℕ × ℕ)) : Option (List (ℕ × DyadQ)) :=
  let chunks := buildFBlkCoeffChunks m tauNum bSat
  let l2 := dLn2 prec
  let lC := dLogNatWith prec l2 (fastChoose n1 t)
  let lNout := dLogNatWith prec l2 (n - t * (128 * m))
  let lN := dLogNatWith prec l2 n
  certifyPsiBatchFastAux prec n n1 m t l2 lC lNout lN chunks specs

private lemma certifyPsiBatchFastAux_eq (prec n n1 m t : ℕ) (chunks : List (List ℕ)) :
    ∀ specs : List (ℕ × ℕ × ℕ × ℕ),
      certifyPsiBatchFastAux prec n n1 m t (dLn2 prec)
        (dLogNatWith prec (dLn2 prec) (fastChoose n1 t))
        (dLogNatWith prec (dLn2 prec) (n - t * (128 * m)))
        (dLogNatWith prec (dLn2 prec) n)
        chunks specs =
      certifyPsiBatchAux prec n n1 m t chunks.flatten specs
  | [] => rfl
  | (aNext, qBits, qn, rStar) :: rest => by
    unfold certifyPsiBatchFastAux certifyPsiBatchAux
    rw [certifyPsiFast_eq, certifyPsiBatchFastAux_eq prec n n1 m t chunks rest]

theorem certifyPsiBatchFast_sound {prec n n1 m t tauNum bSat : ℕ}
    {ht : t * (128 * m) ≤ n} {specs : List (ℕ × ℕ × ℕ × ℕ)} {out : List (ℕ × DyadQ)}
    (hcert : certifyPsiBatchFast prec n n1 m t tauNum bSat specs = some out) :
    ∀ p ∈ out, 0 < p.1 ∧ p.1 ≤ n ∧
      psiBound n n1 m t ht ((tauNum : ℝ) / 2) (p.1 - 1) ≤ dyadEval p.2 := by
  unfold certifyPsiBatchFast at hcert
  dsimp only at hcert
  rw [certifyPsiBatchFastAux_eq] at hcert
  exact certifyPsiBatchAux_sound (buildFBlkCoeffChunks_valid m tauNum bSat) specs out hcert

end Papers.hqc_dfr_lean
