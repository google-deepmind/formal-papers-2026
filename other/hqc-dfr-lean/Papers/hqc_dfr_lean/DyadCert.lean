module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.RobbinsTilt
public import Papers.hqc_dfr_lean.Params

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DyadCert: Exact `DyadQ` Arithmetic, Chunked `fBlk` Coefficients & Homogeneous Horner Evaluator

Provides:
1. Exact nonnegative dyadic rationals `DyadQ := ℕ × ℕ` (`num / 2^shift`) using primitive
   bitshifts (`<<<`), with exact `dyadLe`, `dyadAdd`, `dyadSub`, `dyadMul`, `dyadRoundUp`,
   `dyadLtPow2Neg`, and `dyadMulRatLtPow2Neg`.
2. Low-depth chunked `fBlk` coefficient builder `buildFBlkCoeffChunks` (using `fastChooseChunks`
   and `repeatBin`-backed `hypTailRecFast`) and chunked weighted homogeneous Horner evaluator
   `homogEvalChunks`.
-/

@[expose] public section

namespace Papers.hqc_dfr_lean

open scoped BigOperators

/-! ### Part 1: Exact Nonnegative Dyadic Rationals `DyadQ` -/

/-- Exact nonnegative dyadic rational `(num, shift)` denoting `num / 2^shift`. -/
abbrev DyadQ := ℕ × ℕ

/-- Real value of a `DyadQ`. -/
noncomputable def dyadEval (d : DyadQ) : ℝ :=
  (d.1 : ℝ) / (2 : ℝ) ^ d.2

lemma dyadEval_nonneg (d : DyadQ) : 0 ≤ dyadEval d :=
  div_nonneg (Nat.cast_nonneg _) (pow2R_pos d.2).le

/-- Zero as an exact dyadic rational `(0, 0)`. -/
def dyadZero : DyadQ := (0, 0)

/-- One as an exact dyadic rational `(1, 0)`. -/
def dyadOne : DyadQ := (1, 0)

@[simp] lemma dyadEval_zero : dyadEval dyadZero = 0 := by simp [dyadEval, dyadZero]
@[simp] lemma dyadEval_one : dyadEval dyadOne = 1 := by simp [dyadEval, dyadOne]

/-- Exact decidable order `a ≤ b` on `DyadQ`. -/
def dyadLe (a b : DyadQ) : Bool :=
  if a.2 ≤ b.2 then
    decide (a.1 <<< (b.2 - a.2) ≤ b.1)
  else
    decide (a.1 ≤ b.1 <<< (a.2 - b.2))

lemma dyadLe_sound {a b : DyadQ} (h : dyadLe a b = true) : dyadEval a ≤ dyadEval b := by
  unfold dyadLe at h
  unfold dyadEval
  split_ifs at h with hsh
  · have hnat : a.1 * 2 ^ (b.2 - a.2) ≤ b.1 := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hR : (a.1 : ℝ) * (2 : ℝ) ^ (b.2 - a.2) ≤ (b.1 : ℝ) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ b.2 = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ (b.2 - a.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [div_le_div_iff₀ (pow2R_pos a.2) (pow2R_pos b.2), hpow]
    nlinarith [pow2R_pos a.2]
  · have hsh' : b.2 ≤ a.2 := Nat.le_of_not_ge hsh
    have hnat : a.1 ≤ b.1 * 2 ^ (a.2 - b.2) := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hR : (a.1 : ℝ) ≤ (b.1 : ℝ) * (2 : ℝ) ^ (a.2 - b.2) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ a.2 = (2 : ℝ) ^ b.2 * (2 : ℝ) ^ (a.2 - b.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [div_le_div_iff₀ (pow2R_pos a.2) (pow2R_pos b.2), hpow]
    nlinarith [pow2R_pos b.2]

/-- Exact decidable strict inequality `d < 2^(-target)`. -/
def dyadLtPow2Neg (d : DyadQ) (target : ℕ) : Bool :=
  if target ≤ d.2 then
    decide (d.1 < 1 <<< (d.2 - target))
  else
    decide (d.1 <<< (target - d.2) < 1)

lemma dyadLtPow2Neg_sound {d : DyadQ} {target : ℕ} (h : dyadLtPow2Neg d target = true) :
    dyadEval d < (2 : ℝ) ^ (-(target : ℤ)) := by
  unfold dyadLtPow2Neg at h
  unfold dyadEval
  rw [zpow_neg, zpow_natCast, ← one_div]
  split_ifs at h with hsh
  · have hnat : d.1 < 2 ^ (d.2 - target) := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hR : (d.1 : ℝ) < (2 : ℝ) ^ (d.2 - target) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ d.2 = (2 : ℝ) ^ target * (2 : ℝ) ^ (d.2 - target) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [div_lt_div_iff₀ (pow2R_pos d.2) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos target]
  · have hsh' : d.2 ≤ target := Nat.le_of_not_ge hsh
    have hnat : d.1 * 2 ^ (target - d.2) < 1 := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hR : (d.1 : ℝ) * (2 : ℝ) ^ (target - d.2) < 1 := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ target = (2 : ℝ) ^ d.2 * (2 : ℝ) ^ (target - d.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [div_lt_div_iff₀ (pow2R_pos d.2) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos d.2]

/-- Exact decidable strict inequality `d * (num / den) < 2^(-target)` for `den > 0`. -/
def dyadMulRatLtPow2Neg (d : DyadQ) (num den target : ℕ) : Bool :=
  if target ≤ d.2 then
    decide (d.1 * num < den <<< (d.2 - target))
  else
    decide ((d.1 * num) <<< (target - d.2) < den)

lemma dyadMulRatLtPow2Neg_sound {d : DyadQ} {num den target : ℕ} (hden : 0 < den)
    (h : dyadMulRatLtPow2Neg d num den target = true) :
    dyadEval d * ((num : ℝ) / (den : ℝ)) < (2 : ℝ) ^ (-(target : ℤ)) := by
  unfold dyadMulRatLtPow2Neg at h
  unfold dyadEval
  rw [zpow_neg, zpow_natCast, ← one_div, div_mul_div_comm]
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  split_ifs at h with hsh
  · have hnat : d.1 * num < den * 2 ^ (d.2 - target) := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hR : (d.1 : ℝ) * (num : ℝ) < (den : ℝ) * (2 : ℝ) ^ (d.2 - target) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ d.2 = (2 : ℝ) ^ target * (2 : ℝ) ^ (d.2 - target) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [div_lt_div_iff₀ (mul_pos (pow2R_pos d.2) hdenR) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos target]
  · have hsh' : d.2 ≤ target := Nat.le_of_not_ge hsh
    have hnat : d.1 * num * 2 ^ (target - d.2) < den := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hR : (d.1 : ℝ) * (num : ℝ) * (2 : ℝ) ^ (target - d.2) < (den : ℝ) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ target = (2 : ℝ) ^ d.2 * (2 : ℝ) ^ (target - d.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [div_lt_div_iff₀ (mul_pos (pow2R_pos d.2) hdenR) (pow2R_pos target), hpow]
    nlinarith [pow2R_pos d.2]

/-- Exact addition of `DyadQ`. -/
def dyadAdd (a b : DyadQ) : DyadQ :=
  if a.2 ≤ b.2 then
    ((a.1 <<< (b.2 - a.2)) + b.1, b.2)
  else
    (a.1 + (b.1 <<< (a.2 - b.2)), a.2)

lemma dyadEval_add (a b : DyadQ) : dyadEval (dyadAdd a b) = dyadEval a + dyadEval b := by
  unfold dyadAdd dyadEval
  split_ifs with hsh
  · have hpow : (2 : ℝ) ^ b.2 = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ (b.2 - a.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [Nat.shiftLeft_eq]
    push_cast
    rw [add_div, hpow, mul_div_mul_right _ _ (pow2R_pos (b.2 - a.2)).ne']
  · have hsh' : b.2 ≤ a.2 := Nat.le_of_not_ge hsh
    have hpow : (2 : ℝ) ^ a.2 = (2 : ℝ) ^ b.2 * (2 : ℝ) ^ (a.2 - b.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [Nat.shiftLeft_eq]
    push_cast
    rw [add_div, hpow, mul_div_mul_right _ _ (pow2R_pos (a.2 - b.2)).ne']

/-- Exact subtraction `b - a` on `DyadQ` (valid when `dyadLe a b = true`). -/
def dyadSub (b a : DyadQ) : DyadQ :=
  if a.2 ≤ b.2 then
    (b.1 - (a.1 <<< (b.2 - a.2)), b.2)
  else
    ((b.1 <<< (a.2 - b.2)) - a.1, a.2)

lemma dyadEval_sub {a b : DyadQ} (h : dyadLe a b = true) :
    dyadEval (dyadSub b a) = dyadEval b - dyadEval a := by
  unfold dyadLe at h
  unfold dyadSub dyadEval
  split_ifs at h ⊢ with hsh
  · have hnat : a.1 * 2 ^ (b.2 - a.2) ≤ b.1 := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hpow : (2 : ℝ) ^ b.2 = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ (b.2 - a.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh]
    rw [Nat.shiftLeft_eq, Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_div,
      hpow, mul_div_mul_right _ _ (pow2R_pos (b.2 - a.2)).ne']
  · have hsh' : b.2 ≤ a.2 := Nat.le_of_not_ge hsh
    have hnat : a.1 ≤ b.1 * 2 ^ (a.2 - b.2) := by
      simpa [Nat.shiftLeft_eq] using of_decide_eq_true h
    have hpow : (2 : ℝ) ^ a.2 = (2 : ℝ) ^ b.2 * (2 : ℝ) ^ (a.2 - b.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hsh']
    rw [Nat.shiftLeft_eq, Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_div,
      hpow, mul_div_mul_right _ _ (pow2R_pos (a.2 - b.2)).ne']

/-- Exact multiplication of `DyadQ`. -/
def dyadMul (a b : DyadQ) : DyadQ :=
  (a.1 * b.1, a.2 + b.2)

lemma dyadEval_mul (a b : DyadQ) : dyadEval (dyadMul a b) = dyadEval a * dyadEval b := by
  unfold dyadMul dyadEval
  push_cast
  rw [pow_add, div_mul_div_comm]

/-- Outward-rounded shift normalization keeping `DyadQ` numerator compact. -/
def dyadRoundUp (keepBits : ℕ) (d : DyadQ) : DyadQ :=
  let bl := Nat.log2 d.1
  if keepBits < bl ∧ keepBits < d.2 then
    let drop := Min.min (bl - keepBits) d.2
    let step := 1 <<< drop
    ((d.1 + step - 1) >>> drop, d.2 - drop)
  else
    d

lemma dyadRoundUp_sound (keepBits : ℕ) (d : DyadQ) :
    dyadEval d ≤ dyadEval (dyadRoundUp keepBits d) := by
  unfold dyadRoundUp
  dsimp only
  split_ifs with h
  · unfold dyadEval
    set drop := Min.min (Nat.log2 d.1 - keepBits) d.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
    have hdrop : drop ≤ d.2 := min_le_right _ _
    have hstep_pos : 0 < 2 ^ drop := by positivity
    have hceil : d.1 ≤ ((d.1 + 2 ^ drop - 1) / 2 ^ drop) * 2 ^ drop := by
      have hdm : ((d.1 + 2 ^ drop - 1) / 2 ^ drop) * 2 ^ drop +
          (d.1 + 2 ^ drop - 1) % 2 ^ drop = d.1 + 2 ^ drop - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (d.1 + 2 ^ drop - 1) hstep_pos
      omega
    have hceilR : (d.1 : ℝ) ≤ (((d.1 + 2 ^ drop - 1) / 2 ^ drop : ℕ) : ℝ) * (2 : ℝ) ^ drop := by
      exact_mod_cast hceil
    have hpow : (2 : ℝ) ^ d.2 = (2 : ℝ) ^ (d.2 - drop) * (2 : ℝ) ^ drop := by
      rw [← pow_add, Nat.sub_add_cancel hdrop]
    rw [div_le_div_iff₀ (pow2R_pos d.2) (pow2R_pos (d.2 - drop)), hpow]
    nlinarith [pow2R_pos (d.2 - drop)]
  · exact le_rfl

/-! ### Part 2: Incremental `fBlk` Coefficients & Weighted Homogeneous Horner Evaluator -/

/-- Valid precomputed `fBlk` upper-bound table for `b = 32*m .. 128*m` (length `96*m + 1`).
Entry `k` upper-bounds `2 * C(128*m, 32*m + k) * fBlk m (tauNum / 2) (32*m + k)`. -/
def FBlkCoeffsValid (m tauNum : ℕ) (coeffs : List ℕ) : Prop :=
  coeffs.length = 96 * m + 1 ∧
  ∀ k ≤ 96 * m,
    2 * (Nat.choose (128 * m) (32 * m + k) : ℝ) *
      fBlk m ((tauNum : ℝ) / 2) (32 * m + k) ≤ (coeffs.getD k 0 : ℝ)

/-- Inner hypergeometric tail sum `∑_{i=0}^{steps-1} 2 * C(h, j + i) * C(h, r - i)` via exact
incremental binomial recurrences (zero list traversals!). -/
def hypTailRecAux (h : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | steps + 1, j, r, c1, c2, acc =>
    let acc' := acc + 2 * c1 * c2
    let c1' := c1 * (h - j) / (j + 1)
    let c2' := if r = 0 then 0 else c2 * r / (h - r + 1)
    hypTailRecAux h steps (j + 1) (r - 1) c1' c2' acc'

private lemma hypTailRecAux_eq (h : ℕ) :
    ∀ (steps j r acc : ℕ), r ≤ h → steps ≤ r + 1 →
      hypTailRecAux h steps j r (Nat.choose h j) (Nat.choose h r) acc =
        acc + ∑ i ∈ Finset.range steps, 2 * Nat.choose h (j + i) * Nat.choose h (r - i)
  | 0, _, _, acc, _, _ => by simp [hypTailRecAux]
  | steps + 1, j, r, acc, hrh, hsteps => by
    unfold hypTailRecAux
    have hc1 : Nat.choose h j * (h - j) / (j + 1) = Nat.choose h (j + 1) := by
      have hmul := Nat.choose_succ_right_eq h j
      have h1 : Nat.choose h j * (h - j) = Nat.choose h (j + 1) * (j + 1) := by
        simpa [Nat.mul_comm] using hmul.symm
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    cases r with
    | zero =>
      have hst0 : steps = 0 := by omega
      subst hst0
      simp [hypTailRecAux]
    | succ r' =>
      have hc2 : (if r' + 1 = 0 then 0 else Nat.choose h (r' + 1) * (r' + 1) / (h - (r' + 1) + 1)) =
          Nat.choose h r' := by
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hmul := Nat.choose_succ_right_eq h r'
        have hsub : h - (r' + 1) + 1 = h - r' := by omega
        have hpos : 0 < h - r' := by omega
        rw [hsub, hmul, Nat.mul_div_cancel _ hpos]
      rw [hc1, hc2]
      have hsub1 : r' + 1 - 1 = r' := by omega
      rw [hsub1, hypTailRecAux_eq h steps (j + 1) r' _ (by omega) (by omega)]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.sub_zero]
      have hshift :
          ∑ x ∈ Finset.range steps, 2 * Nat.choose h (j + 1 + x) * Nat.choose h (r' - x) =
          ∑ x ∈ Finset.range steps,
            2 * Nat.choose h (j + (x + 1)) * Nat.choose h (r' + 1 - (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : j + 1 + x = j + (x + 1) := by omega
        have h2 : r' - x = r' + 1 - (x + 1) := by omega
        rw [h1, h2]
      rw [hshift]
      ring

/-- Compute upper-bound coefficient `≥ 2 * C(128*m, b) * fBlk m (tauNum / 2) b` for `b ≥ 32*m`. -/
def fBlkCoeffAt (m tauNum bSat : ℕ) (rowH rowN : List ℕ) (b : ℕ) : ℕ :=
  let cN := 2 * rowN.getD b 0
  if bSat ≤ b || 96 * m < b then cN
  else
    let h := 64 * m
    let thr := 32 * m
    let hi := Min.min b h
    let c1_0 := rowH.getD thr 0
    let c2_0 := rowH.getD (b - thr) 0
    let tieTerm := tauNum * c1_0 * c2_0
    let strictSum :=
      if thr < hi then
        let c1_1 := c1_0 * (h - thr) / (thr + 1)
        let r0 := b - thr
        let c2_1 := c2_0 * r0 / (h - r0 + 1)
        hypTailRecAux h (hi - thr) (thr + 1) (r0 - 1) c1_1 c2_1 0
      else 0
    Min.min cN (254 * (tieTerm + strictSum))

/-- Build the full coefficient list of length `96 * m + 1` for `b = 32*m .. 128*m`. -/
def buildFBlkCoeffs (m tauNum bSat : ℕ) : List ℕ :=
  let rowH := fastChooseRow (64 * m)
  let rowN := fastChooseRow (128 * m)
  (List.range (96 * m + 1)).map (fun k => fBlkCoeffAt m tauNum bSat rowH rowN (32 * m + k))

/-- Soundness of `buildFBlkCoeffs`: unconditional for EVERY `m, tauNum, bSat`! -/
theorem buildFBlkCoeffs_valid (m tauNum bSat : ℕ) :
    FBlkCoeffsValid m tauNum (buildFBlkCoeffs m tauNum bSat) := by
  refine ⟨by simp [buildFBlkCoeffs], ?_⟩
  intro k hk
  set b := 32 * m + k
  have hb_ge : 32 * m ≤ b := by omega
  have hb_le : b ≤ 128 * m := by omega
  have hget : (buildFBlkCoeffs m tauNum bSat).getD k 0 =
      fBlkCoeffAt m tauNum bSat (fastChooseRow (64 * m)) (fastChooseRow (128 * m)) b := by
    unfold buildFBlkCoeffs
    have hlt : k < (List.range (96 * m + 1)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  rw [hget]
  unfold fBlkCoeffAt
  have hcN : (fastChooseRow (128 * m)).getD b 0 = Nat.choose (128 * m) b :=
    fastChooseRow_getD (128 * m) b
  dsimp only
  rw [hcN]
  by_cases hcut : (decide (bSat ≤ b) || decide (96 * m < b)) = true
  · simp only [hcut, ↓reduceIte]
    -- Saturated / trivial upper bound `fBlk <= 1`
    push_cast
    have h1 := fBlk_le_one m ((tauNum : ℝ) / 2) b
    have hc_nn : (0 : ℝ) ≤ 2 * (Nat.choose (128 * m) b : ℝ) := by positivity
    nlinarith
  · have hcutF : (decide (bSat ≤ b) || decide (96 * m < b)) = false := by
      cases hb : (decide (bSat ≤ b) || decide (96 * m < b)) <;> simp_all
    simp only [hcutF, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hcut
    obtain ⟨_, hb96⟩ := hcut
    set h := 64 * m
    set thr := 32 * m
    set hi := Min.min b h
    have hc1_0 : (fastChooseRow h).getD thr 0 = Nat.choose h thr := fastChooseRow_getD h thr
    have hc2_0 : (fastChooseRow h).getD (b - thr) 0 = Nat.choose h (b - thr) :=
      fastChooseRow_getD h (b - thr)
    rw [hc1_0, hc2_0]
    have hbr_le : b - thr ≤ h := by omega
    have hthr_le_hi : thr ≤ hi := le_min hb_ge (by omega)
    -- Show `2 * C(128*m, b) * fBlk m (tauNum / 2) b = min (2 * C(128*m, b)) (254 * (...))`
    have hch_pos : (0 : ℝ) < (Nat.choose (128 * m) b : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hb_le)
    have hmin_eq : 2 * (Nat.choose (128 * m) b : ℝ) * fBlk m ((tauNum : ℝ) / 2) b =
        Min.min (2 * (Nat.choose (128 * m) b : ℝ))
          (254 * (2 * ∑ j ∈ Finset.range (b + 1),
            (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
              ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)))) := by
      unfold fBlk hypExp
      have h2c : (0 : ℝ) ≤ 2 * (Nat.choose (128 * m) b : ℝ) := by positivity
      rw [mul_min_of_nonneg _ _ h2c, mul_one]
      congr 1
      have hnb : 128 * m - 64 * m = h := by omega
      rw [hnb]
      have hsum_cast :
          (∑ x ∈ Finset.range (b + 1),
            ((Nat.choose (64 * m) x * Nat.choose h (b - x) : ℕ) : ℝ) *
              ((if 32 * m < x then (1 : ℝ) else 0) +
                (if x = 32 * m then (tauNum : ℝ) / 2 else 0))) =
          ∑ x ∈ Finset.range (b + 1),
            (Nat.choose h x * Nat.choose h (b - x) : ℝ) *
              ((if thr < x then (1 : ℝ) else 0) + (if x = thr then (tauNum : ℝ) / 2 else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Nat.cast_mul, h, thr]
      rw [hsum_cast]
      field_simp [hch_pos.ne']
    -- Now evaluate `2 * ∑ j ∈ range (b+1), ...` as a natural number!
    have hsum_eq :
        2 * (∑ j ∈ Finset.range (b + 1),
          (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
            ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0))) =
        ((tauNum * Nat.choose h thr * Nat.choose h (b - thr) +
          if thr < hi then
            hypTailRecAux h (hi - thr) (thr + 1) (b - thr - 1)
              (Nat.choose h thr * (h - thr) / (thr + 1))
              (Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1)) 0
          else 0 : ℕ) : ℝ) := by
      -- First rewrite LHS sum over `j ∈ range (b+1)` to `j = thr` plus `j ∈ Ico (thr+1) (hi+1)`
      have hterm_zero : ∀ j ∈ Finset.range (b + 1), j > hi →
          (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
            ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)) = 0 := by
        intro j hj hgt
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjh : h < j := by omega
        rw [Nat.choose_eq_zero_of_lt hjh]; simp
      have hsub_hi : Finset.range (hi + 1) ⊆ Finset.range (b + 1) :=
        Finset.range_mono (by omega)
      have htrunc :
          (∑ j ∈ Finset.range (b + 1),
            (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
              ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0))) =
          ∑ j ∈ Finset.range (hi + 1),
            (Nat.choose h j * Nat.choose h (b - j) : ℝ) *
              ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)) := by
        symm
        refine Finset.sum_subset hsub_hi fun j hj hnot => ?_
        have hgt : j > hi := by
          simp only [Finset.mem_range, not_lt] at hnot; omega
        exact hterm_zero j hj hgt
      rw [htrunc, Finset.mul_sum]
      -- Split `range (hi + 1)` into `{j < thr}`, `{thr}`, and `{thr < j ≤ hi}`
      have hmem_thr : thr ∈ Finset.range (hi + 1) := Finset.mem_range.mpr (by omega)
      have hsplit1 : Finset.range (hi + 1) =
          Finset.range thr ∪ ({thr} ∪ Finset.Ico (thr + 1) (hi + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range thr) ({thr} ∪ Finset.Ico (thr + 1) (hi + 1)) := by
        rw [Finset.disjoint_left]; intro j hj
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj ⊢
        omega
      have hdisj2 : Disjoint ({thr} : Finset ℕ) (Finset.Ico (thr + 1) (hi + 1)) := by
        rw [Finset.disjoint_left]; intro j hj
        simp only [Finset.mem_singleton, Finset.mem_Ico] at hj ⊢; omega
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have hlow0 : (∑ j ∈ Finset.range thr, 2 * ((Nat.choose h j * Nat.choose h (b - j) : ℝ) *
          ((if thr < j then (1 : ℝ) else 0) + (if j = thr then (tauNum : ℝ) / 2 else 0)))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < thr := Finset.mem_range.mp hj
        have h1 : ¬ thr < j := by omega
        have h2 : j ≠ thr := by omega
        simp [h1, h2]
      rw [hlow0, zero_add, Finset.sum_singleton]
      have htie_simp : 2 * ((Nat.choose h thr * Nat.choose h (b - thr) : ℝ) *
          ((if thr < thr then (1 : ℝ) else 0) + (if thr = thr then (tauNum : ℝ) / 2 else 0))) =
          ((tauNum * Nat.choose h thr * Nat.choose h (b - thr) : ℕ) : ℝ) := by
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        push_cast; ring
      rw [htie_simp]
      push_cast
      congr 1
      by_cases hlt : thr < hi
      · simp only [hlt, ↓reduceIte]
        have hc1_1 : Nat.choose h thr * (h - thr) / (thr + 1) = Nat.choose h (thr + 1) := by
          have hmul := Nat.choose_succ_right_eq h thr
          have h1 : Nat.choose h thr * (h - thr) = Nat.choose h (thr + 1) * (thr + 1) := by
            simpa [Nat.mul_comm] using hmul.symm
          rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos thr)]
        have hr0_pos : 0 < b - thr := by omega
        have hc2_1 : Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1) =
            Nat.choose h (b - thr - 1) := by
          have hmul := Nat.choose_succ_right_eq h (b - thr - 1)
          have hadd : b - thr - 1 + 1 = b - thr := by omega
          have hsub : h - (b - thr) + 1 = h - (b - thr - 1) := by omega
          have hpos : 0 < h - (b - thr - 1) := by omega
          rw [hadd] at hmul
          rw [hsub, hmul, Nat.mul_div_cancel _ hpos]
        rw [hc1_1, hc2_1,
          hypTailRecAux_eq h (hi - thr) (thr + 1) (b - thr - 1) 0 (by omega) (by omega),
          zero_add]
        push_cast
        refine Finset.sum_bij (fun j _ => j - (thr + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi_mem
          refine ⟨thr + 1 + i, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at hi_mem ⊢; omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          have h1 : thr < j := by omega
          have h2 : j ≠ thr := by omega
          have h3 : thr + 1 + (j - (thr + 1)) = j := by omega
          have h4 : b - thr - 1 - (j - (thr + 1)) = b - j := by omega
          rw [h3, h4]
          simp only [h1, ↓reduceIte, h2, add_zero, mul_one]
          ring
      · simp only [hlt, ↓reduceIte]
        have hempty : Finset.Ico (thr + 1) (hi + 1) = ∅ := by
          ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty]
    rw [hmin_eq, hsum_eq]
    have hcast_min : ((Min.min (2 * Nat.choose (128 * m) b)
        (254 * (tauNum * Nat.choose h thr * Nat.choose h (b - thr) +
          if thr < hi then
            hypTailRecAux h (hi - thr) (thr + 1) (b - thr - 1)
              (Nat.choose h thr * (h - thr) / (thr + 1))
              (Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1)) 0
          else 0)) : ℕ) : ℝ) =
        Min.min (2 * (Nat.choose (128 * m) b : ℝ))
          (254 * ((tauNum * Nat.choose h thr * Nat.choose h (b - thr) +
            if thr < hi then
              hypTailRecAux h (hi - thr) (thr + 1) (b - thr - 1)
                (Nat.choose h thr * (h - thr) / (thr + 1))
                (Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1)) 0
            else 0 : ℕ) : ℝ)) := by
      rw [Nat.cast_min]; push_cast; rfl
    rw [hcast_min]

/-- Weighted homogeneous Horner evaluator: computes `∑ k, cs[k] * qn^k * rn^(cs.length - 1 - k)`. -/
def homogEvalAux (qn rn : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, qPow, acc => homogEvalAux qn rn cs (qPow * qn) (acc * rn + c * qPow)

/-- Weighted homogeneous Horner evaluator returning `∑ k, cs[k] * qn^k * rn^(cs.length - 1 - k)`. -/
def homogEval (qn rn : ℕ) (cs : List ℕ) : ℕ :=
  homogEvalAux qn rn cs 1 0

private lemma homogEvalAux_eq (qn rn : ℕ) :
    ∀ (cs : List ℕ) (qPow acc : ℕ),
      homogEvalAux qn rn cs qPow acc =
        acc * rn ^ cs.length +
          qPow * ∑ k ∈ Finset.range cs.length, cs.getD k 0 * qn ^ k * rn ^ (cs.length - 1 - k)
  | [], _, acc => by simp [homogEvalAux]
  | c :: rest, qPow, acc => by
    unfold homogEvalAux
    rw [homogEvalAux_eq qn rn rest (qPow * qn) (acc * rn + c * qPow)]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hshift :
        ∑ x ∈ Finset.range rest.length,
          rest.getD x 0 * qn ^ (x + 1) * rn ^ (rest.length - (x + 1)) =
        qn * ∑ x ∈ Finset.range rest.length,
          rest.getD x 0 * qn ^ x * rn ^ (rest.length - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : rest.length - (x + 1) = rest.length - 1 - x := by omega
      rw [hsub, pow_succ]
      ring
    rw [hshift, pow_succ]
    ring

lemma homogEval_eq (qn rn : ℕ) (cs : List ℕ) :
    homogEval qn rn cs =
      ∑ k ∈ Finset.range cs.length, cs.getD k 0 * qn ^ k * rn ^ (cs.length - 1 - k) := by
  simpa [homogEval] using homogEvalAux_eq qn rn cs 1 0

lemma fBlk_eq_zero_of_lt {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {b : ℕ} (hb : b < 32 * m) :
    fBlk m τ b = 0 := by
  have _ := hτ
  unfold fBlk hypExp
  have hsum : (∑ j ∈ Finset.range (b + 1),
      ((Nat.choose (64 * m) j * Nat.choose (128 * m - 64 * m) (b - j) : ℕ) : ℝ) *
        ((if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ¬ 32 * m < j := by omega
    have h2 : j ≠ 32 * m := by omega
    simp [h1, h2]
  dsimp only
  rw [hsum, zero_div, mul_zero, min_eq_right zero_le_one]

/-- Exact upper bound on `binomExp (128 * m) (qn / 2^qBits) (fBlk m (tauNum / 2))`. -/
theorem binomExp_fBlk_le_homogEval {m tauNum qBits qn : ℕ} {coeffs : List ℕ}
    (hvalid : FBlkCoeffsValid m tauNum coeffs) (hqn : qn < 2 ^ qBits) :
    binomExp (128 * m) ((qn : ℝ) / (2 : ℝ) ^ qBits) (fBlk m ((tauNum : ℝ) / 2)) ≤
      (qn : ℝ) ^ (32 * m) * (homogEval qn (2 ^ qBits - qn) coeffs : ℝ) /
        (2 * ((2 : ℝ) ^ qBits) ^ (128 * m)) := by
  set qd := 2 ^ qBits
  set rn := qd - qn
  set q : ℝ := (qn : ℝ) / (2 : ℝ) ^ qBits
  have hqdR : (qd : ℝ) = (2 : ℝ) ^ qBits := by dsimp only [qd]; push_cast; rfl
  have hqd_pos : (0 : ℝ) < (qd : ℝ) := by positivity
  have h1q : 1 - q = (rn : ℝ) / (qd : ℝ) := by
    dsimp only [q, rn]
    rw [← hqdR, Nat.cast_sub hqn.le]
    field_simp [hqd_pos.ne']
  have hlen : coeffs.length = 96 * m + 1 := hvalid.1
  have hrhs_eq :
      (qn : ℝ) ^ (32 * m) * (homogEval qn rn coeffs : ℝ) / (2 * ((2 : ℝ) ^ qBits) ^ (128 * m)) =
      ∑ k ∈ Finset.range (96 * m + 1),
        ((coeffs.getD k 0 : ℝ) / 2) * q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k)) := by
    rw [homogEval_eq, hlen]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 96 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub2 : 128 * m - (32 * m + k) = 96 * m - k := by omega
    have hpow_qd : ((2 : ℝ) ^ qBits) ^ (128 * m) =
        (qd : ℝ) ^ (32 * m + k) * (qd : ℝ) ^ (96 * m - k) := by
      rw [← hqdR, ← pow_add, show 32 * m + k + (96 * m - k) = 128 * m by omega]
    rw [hsub2, h1q, div_pow, pow_add, hpow_qd]
    rw [← hqdR, div_pow]
    have hne1 : (qd : ℝ) ^ (32 * m + k) ≠ 0 := (pow_pos hqd_pos _).ne'
    have hne2 : (qd : ℝ) ^ (96 * m - k) ≠ 0 := (pow_pos hqd_pos _).ne'
    field_simp [hne1, hne2]
  rw [hrhs_eq]
  unfold binomExp
  -- Split `range (128 * m + 1)` into `range (32 * m)` (zero terms) and `Ico (32 * m) (128 * m + 1)`
  have hsplit : Finset.range (128 * m + 1) =
      Finset.range (32 * m) ∪ Finset.Ico (32 * m) (128 * m + 1) := by
    ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (32 * m)) (Finset.Ico (32 * m) (128 * m + 1)) := by
    rw [Finset.disjoint_left]; intro b hb
    simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow0 : (∑ b ∈ Finset.range (32 * m),
      binomPMF (128 * m) q b * fBlk m ((tauNum : ℝ) / 2) b) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [fBlk_eq_zero_of_lt (by positivity) (Finset.mem_range.mp hb), mul_zero]
  rw [hlow0, zero_add]
  have hbij : (∑ b ∈ Finset.Ico (32 * m) (128 * m + 1),
      binomPMF (128 * m) q b * fBlk m ((tauNum : ℝ) / 2) b) =
      ∑ k ∈ Finset.range (96 * m + 1),
        binomPMF (128 * m) q (32 * m + k) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k) := by
    refine Finset.sum_bij (fun b _ => b - 32 * m) ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
    · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_Ico] at hb₁ hb₂; omega
    · intro k hk
      refine ⟨32 * m + k, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      rw [show 32 * m + (b - 32 * m) = b by omega]
  rw [hbij]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ 96 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcf := hvalid.2 k hk_le
  unfold binomPMF
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have h1q_nn : 0 ≤ 1 - q := by rw [h1q]; positivity
  have hfac : (Nat.choose (128 * m) (32 * m + k) : ℝ) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k) ≤
      (coeffs.getD k 0 : ℝ) / 2 := by linarith
  have hpow_nn : 0 ≤ q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k)) :=
    mul_nonneg (pow_nonneg hq_nn _) (pow_nonneg h1q_nn _)
  calc
    (Nat.choose (128 * m) (32 * m + k) : ℝ) * q ^ (32 * m + k) *
        (1 - q) ^ (128 * m - (32 * m + k)) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k)
        = ((Nat.choose (128 * m) (32 * m + k) : ℝ) * fBlk m ((tauNum : ℝ) / 2) (32 * m + k)) *
            (q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k))) := by ring
    _ ≤ ((coeffs.getD k 0 : ℝ) / 2) * (q ^ (32 * m + k) * (1 - q) ^ (128 * m - (32 * m + k))) :=
          mul_le_mul_of_nonneg_right hfac hpow_nn
    _ = ((coeffs.getD k 0 : ℝ) / 2) * q ^ (32 * m + k) *
          (1 - q) ^ (128 * m - (32 * m + k)) := by ring


/-! ### Low-Depth Chunked `fBlk` Coefficients & Homogeneous Horner Evaluation -/

/-- Strict binary-tree hypergeometric tail evaluator (leaves `≤ 16` via `hypTailRecAux`). -/
def hypTailBin (h : ℕ) (rowH : List (List ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, steps, j, r =>
    hypTailRecAux h steps j r (chunkGetD rowH j) (chunkGetD rowH r) 0
  | d + 1, steps, j, r =>
    if steps ≤ 16 then
      hypTailRecAux h steps j r (chunkGetD rowH j) (chunkGetD rowH r) 0
    else
      let half := steps / 2
      hypTailBin h rowH d half j r +
        hypTailBin h rowH d (steps - half) (j + half) (r - half)

private lemma hypTailBin_eq (h : ℕ) :
    ∀ (d steps j r : ℕ), r ≤ h → steps ≤ r + 1 →
      hypTailBin h (fastChooseChunks h) d steps j r =
        ∑ i ∈ Finset.range steps, 2 * Nat.choose h (j + i) * Nat.choose h (r - i)
  | 0, steps, j, r, hrh, hsteps => by
    unfold hypTailBin
    rw [chunkGetD_fastChooseChunks, chunkGetD_fastChooseChunks,
      hypTailRecAux_eq h steps j r 0 hrh hsteps, zero_add]
  | d + 1, steps, j, r, hrh, hsteps => by
    unfold hypTailBin
    dsimp only
    split_ifs with hle
    · rw [chunkGetD_fastChooseChunks, chunkGetD_fastChooseChunks,
        hypTailRecAux_eq h steps j r 0 hrh hsteps, zero_add]
    · set half := steps / 2
      have hhalf_le : half ≤ steps := Nat.div_le_self _ _
      rw [hypTailBin_eq h d half j r hrh (by omega),
        hypTailBin_eq h d (steps - half) (j + half) (r - half) (by omega) (by omega)]
      have hsplit : Finset.range steps = Finset.range (half + (steps - half)) := by
        rw [Nat.add_sub_cancel' hhalf_le]
      rw [hsplit, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : j + half + i = j + (half + i) := by omega
      have h2 : r - half - i = r - (half + i) := by omega
      rw [h1, h2]

/-- Chunked-row version of `fBlkCoeffAt` using `chunkGetD` and strict binary-tree `hypTailBin`. -/
def fBlkCoeffAtFast (m tauNum bSat : ℕ) (rowH rowN : List (List ℕ)) (b : ℕ) : ℕ :=
  let cN := 2 * chunkGetD rowN b
  if bSat ≤ b || 96 * m < b then cN
  else
    let h := 64 * m
    let thr := 32 * m
    let hi := Min.min b h
    let c1_0 := chunkGetD rowH thr
    let c2_0 := chunkGetD rowH (b - thr)
    let tieTerm := tauNum * c1_0 * c2_0
    let strictSum :=
      if thr < hi then
        hypTailBin h rowH 6 (hi - thr) (thr + 1) (b - thr - 1)
      else 0
    Min.min cN (254 * (tieTerm + strictSum))

lemma fBlkCoeffAtFast_eq (m tauNum bSat b : ℕ) :
    fBlkCoeffAtFast m tauNum bSat (fastChooseChunks (64 * m)) (fastChooseChunks (128 * m)) b =
      fBlkCoeffAt m tauNum bSat (fastChooseRow (64 * m)) (fastChooseRow (128 * m)) b := by
  unfold fBlkCoeffAtFast fBlkCoeffAt
  simp only [chunkGetD_fastChooseChunks, fastChooseRow_getD]
  split_ifs with hcut hlt
  · rfl
  · set h := 64 * m
    set thr := 32 * m
    set hi := Min.min b h
    have hb_le : b ≤ 96 * m := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hcut
      exact hcut.2
    have hhi_le : hi ≤ h := min_le_right _ _
    have hhi_le_b : hi ≤ b := min_le_left _ _
    have h1 : Nat.choose h thr * (h - thr) / (thr + 1) = Nat.choose h (thr + 1) := by
      have hmul := Nat.choose_succ_right_eq h thr
      have h1' : Nat.choose h thr * (h - thr) = Nat.choose h (thr + 1) * (thr + 1) := by
        simpa [Nat.mul_comm] using hmul.symm
      rw [h1', Nat.mul_div_cancel _ (Nat.succ_pos thr)]
    have hr0 : 1 ≤ b - thr := by omega
    have h2 : Nat.choose h (b - thr) * (b - thr) / (h - (b - thr) + 1) =
        Nat.choose h (b - thr - 1) := by
      have hmul := Nat.choose_succ_right_eq h (b - thr - 1)
      have heq1 : b - thr - 1 + 1 = b - thr := by omega
      have heq2 : h - (b - thr - 1) = h - (b - thr) + 1 := by omega
      rw [heq1, heq2] at hmul
      rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < h - (b - thr) + 1)]
    rw [h1, h2, hypTailBin_eq h 6 (hi - thr) (thr + 1) (b - thr - 1) (by omega) (by omega),
      hypTailRecAux_eq h (hi - thr) (thr + 1) (b - thr - 1) 0 (by omega) (by omega), zero_add]
  · rfl

/-- Build one chunk of `cnt` consecutive `fBlk` coefficients starting at offset `k`. -/
def fBlkChunkBuild (m tauNum bSat : ℕ) (rowH rowN : List (List ℕ)) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | cnt + 1, k =>
    fBlkCoeffAtFast m tauNum bSat rowH rowN (32 * m + k) ::
      fBlkChunkBuild m tauNum bSat rowH rowN cnt (k + 1)

private lemma fBlkChunkBuild_eq (m tauNum bSat : ℕ) (rowH rowN : List (List ℕ)) :
    ∀ (cnt k : ℕ),
      fBlkChunkBuild m tauNum bSat rowH rowN cnt k =
        (List.range cnt).map (fun j => fBlkCoeffAtFast m tauNum bSat rowH rowN (32 * m + (k + j)))
  | 0, _ => rfl
  | cnt + 1, k => by
    unfold fBlkChunkBuild
    rw [fBlkChunkBuild_eq m tauNum bSat rowH rowN cnt (k + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    congr 1; omega

/-- Build size-32 chunks of `fBlk` coefficients covering `rem` total entries from offset `k`. -/
def fBlkChunksBuildAux (m tauNum bSat : ℕ) (rowH rowN : List (List ℕ)) :
    ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | fuel + 1, k, rem =>
    if rem = 0 then []
    else
      let take := Min.min 32 rem
      fBlkChunkBuild m tauNum bSat rowH rowN take k ::
        fBlkChunksBuildAux m tauNum bSat rowH rowN fuel (k + take) (rem - take)

private lemma fBlkChunksBuildAux_flatten (m tauNum bSat : ℕ) (rowH rowN : List (List ℕ)) :
    ∀ (fuel k rem : ℕ), rem ≤ 32 * fuel →
      (fBlkChunksBuildAux m tauNum bSat rowH rowN fuel k rem).flatten =
        (List.range rem).map (fun j => fBlkCoeffAtFast m tauNum bSat rowH rowN (32 * m + (k + j)))
  | 0, _, rem, hrem => by
    have hr0 : rem = 0 := by omega
    subst hr0; rfl
  | fuel + 1, k, rem, hrem => by
    unfold fBlkChunksBuildAux
    split_ifs with hr0
    · subst hr0; rfl
    · dsimp only
      set take := Min.min 32 rem
      have htake_le : take ≤ rem := min_le_right _ _
      have hrem' : rem - take ≤ 32 * fuel := by
        dsimp only [take]
        rcases le_total 32 rem with h | h
        · rw [min_eq_left h]; omega
        · rw [min_eq_right h]; omega
      rw [List.flatten_cons, fBlkChunkBuild_eq,
        fBlkChunksBuildAux_flatten m tauNum bSat rowH rowN fuel (k + take) (rem - take) hrem']
      have hrange :
          List.range rem = List.range take ++ (List.range (rem - take)).map (take + ·) := by
        have hsum : take + (rem - take) = rem := Nat.add_sub_cancel' htake_le
        conv_lhs => rw [← hsum]
        exact List.range_add
      rw [hrange, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply]
      congr 1; omega

/-- Low-depth chunked `fBlk` coefficient table (`flatten = buildFBlkCoeffs`). -/
def buildFBlkCoeffChunks (m tauNum bSat : ℕ) : List (List ℕ) :=
  let rowH := fastChooseChunks (64 * m)
  let rowN := fastChooseChunks (128 * m)
  let total := 96 * m + 1
  fBlkChunksBuildAux m tauNum bSat rowH rowN (total / 32 + 1) 0 total

theorem buildFBlkCoeffChunks_flatten_eq (m tauNum bSat : ℕ) :
    (buildFBlkCoeffChunks m tauNum bSat).flatten = buildFBlkCoeffs m tauNum bSat := by
  unfold buildFBlkCoeffChunks buildFBlkCoeffs
  dsimp only
  rw [fBlkChunksBuildAux_flatten m tauNum bSat _ _ _ 0 (96 * m + 1) (by omega)]
  refine List.map_congr_left fun a _ => ?_
  rw [Nat.zero_add, fBlkCoeffAtFast_eq]

theorem buildFBlkCoeffChunks_valid (m tauNum bSat : ℕ) :
    FBlkCoeffsValid m tauNum (buildFBlkCoeffChunks m tauNum bSat).flatten := by
  rw [buildFBlkCoeffChunks_flatten_eq]
  exact buildFBlkCoeffs_valid m tauNum bSat

private lemma homogEvalAux_append (qn rn : ℕ) :
    ∀ (xs ys : List ℕ) (qPow acc : ℕ),
      homogEvalAux qn rn (xs ++ ys) qPow acc =
        homogEvalAux qn rn ys (qPow * qn ^ xs.length)
          (acc * rn ^ xs.length + qPow * homogEval qn rn xs)
  | [], ys, qPow, acc => by simp [homogEval, homogEvalAux]
  | c :: xs, ys, qPow, acc => by
    simp only [List.cons_append, homogEvalAux, List.length_cons]
    rw [homogEvalAux_append qn rn xs ys (qPow * qn) (acc * rn + c * qPow)]
    congr 1
    · rw [pow_succ]; ring
    · have h1 : homogEval qn rn (c :: xs) = c * rn ^ xs.length + qn * homogEval qn rn xs := by
        unfold homogEval
        rw [homogEvalAux, homogEvalAux_eq, homogEvalAux_eq]
        ring
      rw [h1, pow_succ]; ring

/-- Low-depth chunked homogeneous Horner evaluator (`stack depth ≤ chunks.length + maxChunkLen`). -/
def homogEvalChunksAux (qn rn : ℕ) : List (List ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | chunk :: rest, qPow, acc =>
    let len := chunk.length
    let val := homogEval qn rn chunk
    homogEvalChunksAux qn rn rest (qPow * fastPow qn len)
      (acc * fastPow rn len + qPow * val)

/-- Low-depth chunked weighted homogeneous Horner evaluator (`= homogEval qn rn chunks.flatten`). -/
def homogEvalChunks (qn rn : ℕ) (chunks : List (List ℕ)) : ℕ :=
  homogEvalChunksAux qn rn chunks 1 0

private lemma homogEvalChunksAux_eq (qn rn : ℕ) :
    ∀ (chunks : List (List ℕ)) (qPow acc : ℕ),
      homogEvalChunksAux qn rn chunks qPow acc = homogEvalAux qn rn chunks.flatten qPow acc
  | [], _, _ => rfl
  | chunk :: rest, qPow, acc => by
    simp only [homogEvalChunksAux, List.flatten_cons, fastPow_eq, homogEvalAux_append]
    exact homogEvalChunksAux_eq qn rn rest _ _

theorem homogEvalChunks_eq (qn rn : ℕ) (chunks : List (List ℕ)) :
    homogEvalChunks qn rn chunks = homogEval qn rn chunks.flatten :=
  homogEvalChunksAux_eq qn rn chunks 1 0

end Papers.hqc_dfr_lean
