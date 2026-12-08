/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.2: Reciprocal Acceptance Test (Algorithm 6 and Lemma 19)

This module formalizes Section 6.3.2 (`sec:samp-reciprocal-test`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Local coin subroutine `coinPMF`**: given an independent bit oracle $\mathcal{O}$ with
   $\Pr[\mathcal{O}() = 0] = B \in (0, 1]$, outputs `1` with probability
   $u = \frac{2(1 - B)}{2 - B}$, `0` with probability $1 - u = \frac{B}{2 - B}$, and uses
   $\frac{2}{2 - B}$ expected calls to $\mathcal{O}$.
2. **Contracted $(+2, -1)$ random walk & generating function $G(z)$**: exact finite-step
   first-passage probabilities `walkHitProb θ i k`, convolution identity, generating-function
   equation $G(z) = 1 - \theta + \theta z G(z)^3$, almost-sure termination $G(1) = 1$ for
   $\theta < 1/3$, exact integrals
   $\int_0^1 G(z)\,dz = 1 - \frac{\theta}{2(1 - \theta)}$ and
   $\int_0^1 z G(z)^3\,dz = \frac{1 - 2\theta}{2(1 - \theta)}$, and harmonic/step-count bound
   $M < 74 / 25$ for $\theta < 9 / 40$.
3. **Algorithm 6 (`ReciprocalTest`) and Lemma 19 (`lem:samp-reciprocal-test`)**: exact output
   probability $\Pr[\mathsf{ReciprocalTest}(\mathcal{O}) = 1] = \frac{1}{2B}$, expected oracle
   calls $\le \frac{3}{B}$, and $O(1)$ expected computational overhead whenever
   $B \ge e^{-3/10}$.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_08616

/-! ### 1. Local Procedure `Coin()` -/

section CoinSubroutine

/-- Probability `u = 2(1 - B) / (2 - B)` that `Coin()` returns `1` (`true`). -/
@[expose] noncomputable def coinProbOne (B : ℝ) : ℝ :=
  2 * (1 - B) / (2 - B)

/-- Probability `1 - u = B / (2 - B)` that `Coin()` returns `0` (`false`). -/
@[expose] noncomputable def coinProbZero (B : ℝ) : ℝ :=
  B / (2 - B)

/-- Expected calls `2 / (2 - B)` to `𝒪` made by one invocation of `Coin()`. -/
@[expose] noncomputable def coinExpectedCalls (B : ℝ) : ℝ :=
  2 / (2 - B)

lemma coinProbOne_add_zero {B : ℝ} (hB : B ≠ 2) :
    coinProbOne B + coinProbZero B = 1 := by
  unfold coinProbOne coinProbZero
  have h : 2 - B ≠ 0 := sub_ne_zero.mpr hB.symm
  field_simp [h]; ring

lemma coinProbOne_nonneg {B : ℝ} (hB1 : B ≤ 1) : 0 ≤ coinProbOne B := by
  unfold coinProbOne
  exact div_nonneg (by linarith) (by linarith)

lemma coinProbOne_lt_one {B : ℝ} (hB0 : 0 < B) (hB1 : B ≤ 1) : coinProbOne B < 1 := by
  unfold coinProbOne
  rw [div_lt_one (by linarith)]; linarith

lemma B_eq_of_coinProbOne {B : ℝ} (hB1 : B ≤ 1) :
    let u := coinProbOne B
    B = 2 * (1 - u) / (2 - u) := by
  intro u
  have h2B : 2 - B ≠ 0 := by linarith
  have h1u : 1 - u = B / (2 - B) := by
    simp only [u, coinProbOne]; field_simp [h2B]; ring
  have h2u : 2 - u = 2 / (2 - B) := by
    simp only [u, coinProbOne]; field_simp [h2B]; ring
  rw [h1u, h2u]
  field_simp [h2B]

lemma coinProbOne_lt_33_div_80 {B : ℝ} (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B) (hB1 : B ≤ 1) :
    coinProbOne B < 33 / 80 := by
  -- `2(1 - B)/(2 - B) < 33/80 ↔ 94 < 127 B ↔ B > 94/127 ≈ 0.740157`,
  -- and `exp(3/10) < 127/94 ≈ 1.35106` (true value `1.3498588...`).
  have hexp_lt : Real.exp (3 / 10 : ℝ) < 127 / 94 := by
    have hb := Real.exp_bound (x := (3 / 10 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    have h1 := (abs_sub_le_iff.mp hb).1
    norm_num at h1 ⊢
    linarith
  have hB_gt : (94 / 127 : ℝ) < B := by
    have hinv : (94 / 127 : ℝ) < (Real.exp (3 / 10 : ℝ))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      norm_num at hexp_lt ⊢
      linarith
    rw [Real.exp_neg] at hBlo
    exact lt_of_lt_of_le hinv hBlo
  unfold coinProbOne
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Exact joint `PMF (Bool × ℕ)` of `(outputBit, oracleCalls)` for local procedure `Coin()`. -/
noncomputable def coinPMF (B : ℝ) (hB0 : 0 < B) (hB1 : B ≤ 1) : PMF (Bool × ℕ) :=
  let w : Bool × ℕ → ℝ≥0∞
    | (_, 0) => 0
    | (true, k + 1) => ENNReal.ofReal ((B / 2) ^ k * (1 - B))
    | (false, k + 1) => ENNReal.ofReal ((B / 2) ^ k * (B / 2))
  ⟨w, by
    have hB2_lt : B / 2 < 1 := by linarith
    have hB2_nn : 0 ≤ B / 2 := by linarith
    have hgeom : HasSum (fun k : ℕ => (B / 2) ^ k) ((1 - B / 2)⁻¹) :=
      hasSum_geometric_of_lt_one hB2_nn hB2_lt
    have hsum_real : HasSum (fun k : ℕ => (B / 2) ^ k * (1 - B) + (B / 2) ^ k * (B / 2)) 1 := by
      have hfactor : ∀ k : ℕ,
          (B / 2) ^ k * (1 - B) + (B / 2) ^ k * (B / 2) = (B / 2) ^ k * (1 - B / 2) := fun k => by
        ring
      simp_rw [hfactor]
      have hmul := hgeom.mul_right (1 - B / 2)
      rwa [inv_mul_cancel₀ (by linarith)] at hmul
    -- Decompose `Bool × ℕ` into `true × ℕ` and `false × ℕ`, then split `0` vs `k + 1`.
    have hpair : HasSum w (∑' k : ℕ, (w (true, k + 1) + w (false, k + 1))) := by
      have h1 : ∑' p : Bool × ℕ, w p = ∑' k : ℕ, (w (true, k + 1) + w (false, k + 1)) := by
        rw [tsum_prod', tsum_bool]
        rw [tsum_eq_zero_add' (f := fun n => w (false, n)) CompleteLattice.summable,
            tsum_eq_zero_add' (f := fun n => w (true, n)) CompleteLattice.summable]
        simp only [w, zero_add]
        rw [add_comm]
        exact (tsum_add (α := ℝ≥0∞)).symm
      rw [← h1]
      exact (CompleteLattice.summable (f := w)).hasSum
    have htot : (∑' k : ℕ, (w (true, k + 1) + w (false, k + 1))) = 1 := by
      have hterm : ∀ k : ℕ, w (true, k + 1) + w (false, k + 1) =
          ENNReal.ofReal ((B / 2) ^ k * (1 - B) + (B / 2) ^ k * (B / 2)) := fun k => by
        simp only [w]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real.summable,
        hsum_real.tsum_eq, ENNReal.ofReal_one]
    rwa [htot] at hpair⟩

lemma coinPMF_prob_true (B : ℝ) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    ((coinPMF B hB0 hB1).map Prod.fst true).toReal = coinProbOne B := by
  have hB2_lt : B / 2 < 1 := by linarith
  have hB2_nn : 0 ≤ B / 2 := by linarith
  have hgeom : HasSum (fun k : ℕ => (B / 2) ^ k * (1 - B)) (coinProbOne B) := by
    have h := (hasSum_geometric_of_lt_one hB2_nn hB2_lt).mul_right (1 - B)
    convert h using 1
    unfold coinProbOne
    field_simp [show (2 : ℝ) - B ≠ 0 by linarith]
  rw [PMF.map_apply, ← ENNReal.toReal_ofReal (coinProbOne_nonneg hB1), ← hgeom.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom.summable]
  congr 1
  rw [tsum_prod', tsum_bool]
  simp only [Bool.true_eq_false, ite_false, tsum_zero, ite_true, zero_add]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  change (0 : ℝ≥0∞) + ∑' k : ℕ, ENNReal.ofReal ((B / 2) ^ k * (1 - B)) = _
  rw [zero_add]

lemma coinPMF_expected_calls (B : ℝ) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    ∑' p : Bool × ℕ, (coinPMF B hB0 hB1 p).toReal * (p.2 : ℝ) = coinExpectedCalls B := by
  have hB2_lt : B / 2 < 1 := by linarith
  have hB2_nn : 0 ≤ B / 2 := by linarith
  have hsum_k :
      HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (B / 2) ^ k) ((1 - B / 2)⁻¹ ^ 2) := by
    -- Standard geometric derivative series `∑ (k + 1) r^k = 1 / (1 - r)^2`.
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := B / 2) (by
      rw [Real.norm_of_nonneg hB2_nn]; exact hB2_lt)
    have h2 := hasSum_geometric_of_lt_one hB2_nn hB2_lt
    have hadd := h1.add h2
    convert hadd using 1
    · ext k; push_cast; ring
    · have hne : (1 - B / 2 : ℝ) ≠ 0 := by linarith
      field_simp [hne]; ring
  have hsum_tot : HasSum (fun k : ℕ =>
      ((B / 2) ^ k * (1 - B) + (B / 2) ^ k * (B / 2)) * ((k + 1 : ℕ) : ℝ))
      (coinExpectedCalls B) := by
    have h := hsum_k.mul_left (1 - B / 2)
    convert h using 1
    · ext k; ring
    · unfold coinExpectedCalls
      have hne : (2 : ℝ) - B ≠ 0 := by linarith
      field_simp [hne]
  have hterm_t : Summable (fun k : ℕ => ((B / 2) ^ k * (1 - B)) * ((k + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
      hsum_tot.summable
  have hterm_f : Summable (fun k : ℕ => ((B / 2) ^ k * (B / 2)) * ((k + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity))
      hsum_tot.summable
  have hst : ∀ k : ℕ,
      (coinPMF B hB0 hB1 (true, k + 1)).toReal * ((k + 1 : ℕ) : ℝ) =
        ((B / 2) ^ k * (1 - B)) * ((k + 1 : ℕ) : ℝ) := fun k => by
    change (ENNReal.ofReal ((B / 2) ^ k * (1 - B))).toReal * ((k + 1 : ℕ) : ℝ) = _
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hsf : ∀ k : ℕ,
      (coinPMF B hB0 hB1 (false, k + 1)).toReal * ((k + 1 : ℕ) : ℝ) =
        ((B / 2) ^ k * (B / 2)) * ((k + 1 : ℕ) : ℝ) := fun k => by
    change (ENNReal.ofReal ((B / 2) ^ k * (B / 2))).toReal * ((k + 1 : ℕ) : ℝ) = _
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hsumm_t : Summable (fun n : ℕ => (coinPMF B hB0 hB1 (true, n)).toReal * (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hst] using hterm_t
  have hsumm_f : Summable (fun n : ℕ => (coinPMF B hB0 hB1 (false, n)).toReal * (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [hsf] using hterm_f
  have hfull_summ :
      Summable (fun p : Bool × ℕ => (coinPMF B hB0 hB1 p).toReal * (p.2 : ℝ)) := by
    rw [summable_prod_of_nonneg (fun _ => by positivity)]
    exact ⟨fun b => by cases b <;> assumption, Summable.of_finite⟩
  rw [hfull_summ.tsum_prod' (fun b => by cases b <;> assumption)]
  rw [tsum_bool, hsumm_t.tsum_eq_zero_add, hsumm_f.tsum_eq_zero_add]
  simp only [hst, hsf, Nat.cast_zero, mul_zero, zero_add]
  rw [← hterm_f.tsum_add hterm_t]
  convert hsum_tot.tsum_eq using 1
  congr 1; ext k; ring

end CoinSubroutine

/-! ### 2. Contracted Walk, Generating Function `G(z)`, and Exact Integrals -/

section ContractedWalk

/-- Upward step probability `θ = u^2 / (1 - u + u^2)` of the contracted walk. -/
@[expose] noncomputable def contractedTheta (u : ℝ) : ℝ :=
  u ^ 2 / (1 - u + u ^ 2)

lemma contractedTheta_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ contractedTheta u := by
  unfold contractedTheta
  have hden : 0 < 1 - u + u ^ 2 := by nlinarith
  exact div_nonneg (pow_nonneg hu0 2) hden.le

lemma contractedTheta_lt_9_div_40 {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 33 / 80) :
    contractedTheta u < 9 / 40 := by
  unfold contractedTheta
  have hden : 0 < 1 - u + u ^ 2 := by nlinarith
  rw [div_lt_iff₀ hden]
  -- `40 u^2 < 9 (1 - u + u^2) ↔ 31 u^2 + 9 u - 9 < 0`.
  -- At `u = 33/80`: `31*(1089/6400) + 9*(33/80) - 9 = 5.2748 + 3.7125 - 9 = -0.0126 < 0`!
  nlinarith

/-- Exact probability `walkHitProbStep θ s i k` that the contracted walk started at height `i`
first reaches `0` at step `s` using `k` upward (`+2`) steps. -/
@[expose] def walkHitProbStep (θ : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => 1
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | s + 1, i + 1, 0 => (1 - θ) * walkHitProbStep θ s i 0
  | s + 1, i + 1, k + 1 =>
      (1 - θ) * walkHitProbStep θ s i (k + 1) + θ * walkHitProbStep θ s (i + 3) k

/-- Exact probability `walkHitProb θ i k` that the walk started at height `i` hits `0`
with `k` upward steps (necessarily in `i + 3 * k` steps). -/
@[expose] def walkHitProb (θ : ℝ) (i k : ℕ) : ℝ :=
  walkHitProbStep θ (i + 3 * k) i k

lemma walkHitProbStep_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ s i k, 0 ≤ walkHitProbStep θ s i k
  | 0, 0, 0 => by simp [walkHitProbStep]
  | 0, 0, _ + 1 => by simp [walkHitProbStep]
  | 0, _ + 1, _ => by simp [walkHitProbStep]
  | _ + 1, 0, _ => by simp [walkHitProbStep]
  | s + 1, i + 1, 0 => mul_nonneg (by linarith) (walkHitProbStep_nonneg hθ0 hθ1 s i 0)
  | s + 1, i + 1, k + 1 =>
      add_nonneg
        (mul_nonneg (by linarith) (walkHitProbStep_nonneg hθ0 hθ1 s i (k + 1)))
        (mul_nonneg hθ0 (walkHitProbStep_nonneg hθ0 hθ1 s (i + 3) k))

lemma walkHitProb_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i k : ℕ) :
    0 ≤ walkHitProb θ i k :=
  walkHitProbStep_nonneg hθ0 hθ1 _ _ _

lemma walkHitProbStep_eq_zero_of_ne (θ : ℝ) :
    ∀ s i k, s ≠ i + 3 * k → walkHitProbStep θ s i k = 0
  | 0, 0, 0, h => absurd rfl h
  | 0, 0, _ + 1, _ => rfl
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, _ => rfl
  | s + 1, i + 1, 0, h => by
      simp only [walkHitProbStep]
      rw [walkHitProbStep_eq_zero_of_ne θ s i 0 (by omega), mul_zero]
  | s + 1, i + 1, k + 1, h => by
      simp only [walkHitProbStep]
      rw [walkHitProbStep_eq_zero_of_ne θ s i (k + 1) (by omega),
          walkHitProbStep_eq_zero_of_ne θ s (i + 3) k (by omega)]
      ring

/-- Total first-hitting mass within `S` steps is at most `1`. -/
private lemma sum_walkHitProbStep_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ S i, ∑ s ∈ Finset.range (S + 1),
      ∑ k ∈ Finset.range (S + 1), walkHitProbStep θ s i k ≤ 1 := by
  intro S
  induction S with
  | zero =>
    intro i
    cases i <;> simp [walkHitProbStep]
  | succ m ih =>
    intro i
    cases i with
    | zero =>
      -- Only `s = 0, k = 0` contributes `1`.
      rw [Finset.sum_range_succ']
      have htail : ∑ s ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.range (m + 2), walkHitProbStep θ (s + 1) 0 k = 0 :=
        Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => rfl
      rw [htail, zero_add, Finset.sum_range_succ']
      have h0 : ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ 0 0 (k + 1) = 0 :=
        Finset.sum_eq_zero fun k _ => rfl
      rw [h0, zero_add]; simp [walkHitProbStep]
    | succ i' =>
      rw [Finset.sum_range_succ']
      have h0 : ∑ k ∈ Finset.range (m + 2), walkHitProbStep θ 0 (i' + 1) k = 0 :=
        Finset.sum_eq_zero fun k _ => rfl
      rw [h0, add_zero]
      -- Expand `walkHitProbStep θ (s + 1) (i' + 1) k` over `k ∈ range (m + 2)`.
      have hstep : ∀ s ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.range (m + 2), walkHitProbStep θ (s + 1) (i' + 1) k ≤
          (1 - θ) * (∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' k) +
          θ * (∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s (i' + 3) k) := by
        intro s hs
        rw [Finset.sum_range_succ']
        simp only [walkHitProbStep]
        have hzero : walkHitProbStep θ s i' (m + 1) = 0 := by
          apply walkHitProbStep_eq_zero_of_ne
          have := Finset.mem_range.mp hs; omega
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : (1 - θ) * walkHitProbStep θ s i' 0 +
            (1 - θ) * ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' (k + 1) =
            (1 - θ) * ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' k := by
          have hsplit : ∑ k ∈ Finset.range (m + 2), walkHitProbStep θ s i' k =
              walkHitProbStep θ s i' 0 +
              ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' (k + 1) := by
            rw [Finset.sum_range_succ']; ring
          have h2 : ∑ k ∈ Finset.range (m + 2), walkHitProbStep θ s i' k =
              ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' k := by
            rw [Finset.sum_range_succ, hzero, add_zero]
          rw [← mul_add, ← hsplit, h2]
        linarith
      calc ∑ s ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.range (m + 2), walkHitProbStep θ (s + 1) (i' + 1) k
          ≤ ∑ s ∈ Finset.range (m + 1),
              ((1 - θ) * (∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' k) +
               θ * (∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s (i' + 3) k)) :=
            Finset.sum_le_sum hstep
        _ = (1 - θ) * (∑ s ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s i' k) +
            θ * (∑ s ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (m + 1), walkHitProbStep θ s (i' + 3) k) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 - θ) * 1 + θ * 1 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (ih i') (by linarith))
              (mul_le_mul_of_nonneg_left (ih (i' + 3)) hθ0)
        _ = 1 := by ring

lemma sum_walkHitProb_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i N : ℕ) :
    ∑ k ∈ Finset.range N, walkHitProb θ i k ≤ 1 := by
  let S := i + 3 * N
  calc ∑ k ∈ Finset.range N, walkHitProb θ i k
      = ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (S + 1), walkHitProbStep θ s i k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmem : i + 3 * k ∈ Finset.range (S + 1) := by
          rw [Finset.mem_range] at hk ⊢; omega
        rw [Finset.sum_eq_single (i + 3 * k)]
        · rfl
        · intro s _ hne; exact walkHitProbStep_eq_zero_of_ne θ s i k hne
        · intro hnot; exact absurd hmem hnot
    _ ≤ ∑ k ∈ Finset.range (S + 1),
          ∑ s ∈ Finset.range (S + 1), walkHitProbStep θ s i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => walkHitProbStep_nonneg hθ0 hθ1 _ _ _)
    _ = ∑ s ∈ Finset.range (S + 1), ∑ k ∈ Finset.range (S + 1), walkHitProbStep θ s i k :=
        Finset.sum_comm
    _ ≤ 1 := sum_walkHitProbStep_le_one hθ0 hθ1 S i

/-- First-passage convolution identity for `walkHitProbStep`. -/
private lemma walkHitProbStep_add (θ : ℝ) :
    ∀ s i j k,
      walkHitProbStep θ s (i + j) k =
        ∑ s₁ ∈ Finset.range (s + 1), ∑ k₁ ∈ Finset.range (k + 1),
          walkHitProbStep θ s₁ i k₁ * walkHitProbStep θ (s - s₁) j (k - k₁) := by
  intro s
  induction s with
  | zero =>
    intro i j k
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    cases i with
    | zero =>
      cases j with
      | zero =>
        cases k with
        | zero => simp [walkHitProbStep]
        | succ k' =>
          symm
          refine Finset.sum_eq_zero fun x _ => ?_
          cases x <;> simp [walkHitProbStep]
      | succ j' =>
        rw [zero_add]
        simp only [walkHitProbStep]
        symm
        exact Finset.sum_eq_zero fun x _ => by simp
    | succ i' =>
      rw [Nat.succ_add]
      simp only [walkHitProbStep]
      symm
      exact Finset.sum_eq_zero fun x _ => by simp
  | succ s ih =>
    intro i j k
    cases i with
    | zero =>
      rw [zero_add, Finset.sum_range_succ']
      have htail : ∑ r ∈ Finset.range (s + 1), ∑ k₁ ∈ Finset.range (k + 1),
          walkHitProbStep θ (r + 1) 0 k₁ *
            walkHitProbStep θ (s + 1 - (r + 1)) j (k - k₁) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k₁ _ => by simp [walkHitProbStep]
      rw [htail, zero_add, Finset.sum_range_succ']
      have hk_tail : ∑ r ∈ Finset.range k,
          walkHitProbStep θ 0 0 (r + 1) * walkHitProbStep θ (s + 1 - 0) j (k - (r + 1)) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [walkHitProbStep]
      rw [hk_tail, zero_add]; simp [walkHitProbStep]
    | succ i' =>
      rw [Nat.succ_add]
      rw [Finset.sum_range_succ']
      have h0 : ∑ k₁ ∈ Finset.range (k + 1),
          walkHitProbStep θ 0 (i' + 1) k₁ * walkHitProbStep θ (s + 1 - 0) j (k - k₁) = 0 :=
        Finset.sum_eq_zero fun k₁ _ => by simp [walkHitProbStep]
      rw [h0, add_zero]
      cases k with
      | zero =>
        simp only [walkHitProbStep, Nat.succ_sub_succ_eq_sub]
        rw [ih i' j 0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        simp only [walkHitProbStep, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
        ring
      | succ k' =>
        simp only [walkHitProbStep, Nat.succ_sub_succ_eq_sub]
        have h3 : i' + j + 3 = (i' + 3) + j := by omega
        rw [h3, ih i' j (k' + 1), ih (i' + 3) j k', Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_range_succ' (f := fun k₁ =>
          walkHitProbStep θ (s₁ + 1) (i' + 1) k₁ *
            walkHitProbStep θ (s - s₁) j (k' + 1 - k₁))]
        rw [Finset.sum_range_succ' (f := fun k₁ =>
          (1 - θ) * (walkHitProbStep θ s₁ i' k₁ *
            walkHitProbStep θ (s - s₁) j (k' + 1 - k₁)))]
        simp only [walkHitProbStep, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        rw [add_right_comm, ← Finset.sum_add_distrib]
        have hsum_eq :
            ∑ x ∈ Finset.range (k' + 1),
              ((1 - θ) * (walkHitProbStep θ s₁ i' (x + 1) *
                  walkHitProbStep θ (s - s₁) j (k' - x)) +
               θ * (walkHitProbStep θ s₁ (i' + 3) x *
                  walkHitProbStep θ (s - s₁) j (k' - x))) =
            ∑ x ∈ Finset.range (k' + 1),
              ((1 - θ) * walkHitProbStep θ s₁ i' (x + 1) +
                θ * walkHitProbStep θ s₁ (i' + 3) x) *
                walkHitProbStep θ (s - s₁) j (k' - x) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum_eq]; ring

/-- First-passage convolution identity for `walkHitProb`:
`p(i + j, k) = ∑_{k₁ = 0}^k p(i, k₁) * p(j, k - k₁)`. -/
theorem walkHitProb_add (θ : ℝ) (i j k : ℕ) :
    walkHitProb θ (i + j) k =
      ∑ k₁ ∈ Finset.range (k + 1), walkHitProb θ i k₁ * walkHitProb θ j (k - k₁) := by
  unfold walkHitProb
  rw [walkHitProbStep_add θ (i + j + 3 * k) i j k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  have hk₁_le : k₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have hmem : i + 3 * k₁ ∈ Finset.range (i + j + 3 * k + 1) := by
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (i + 3 * k₁)]
  · have hsub : i + j + 3 * k - (i + 3 * k₁) = j + 3 * (k - k₁) := by omega
    rw [hsub]
  · intro s₁ _ hne
    rw [walkHitProbStep_eq_zero_of_ne θ s₁ i k₁ hne, zero_mul]
  · intro hnot; exact absurd hmem hnot

lemma walkHitProb_one_zero (θ : ℝ) : walkHitProb θ 1 0 = 1 - θ := by
  simp [walkHitProb, walkHitProbStep]

lemma walkHitProb_one_succ (θ : ℝ) (k : ℕ) :
    walkHitProb θ 1 (k + 1) = θ * walkHitProb θ 3 k := by
  unfold walkHitProb
  have h1 : 1 + 3 * (k + 1) = (3 + 3 * k) + 1 := by omega
  have h2 : 3 + 3 * k = (2 + 3 * k) + 1 := by omega
  rw [h1]
  simp only [walkHitProbStep]
  have h0 : walkHitProbStep θ (3 + 3 * k) 0 (k + 1) = 0 := by
    rw [h2]; rfl
  rw [h0, mul_zero, zero_add]

/-- Generating function `G(z) = ∑_{k ≥ 0} walkHitProb θ 1 k * z^k`. -/
@[expose] noncomputable def walkGF (θ z : ℝ) : ℝ :=
  ∑' k : ℕ, walkHitProb θ 1 k * z ^ k

lemma summable_walkHitProb_mul_pow {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    Summable (fun k : ℕ => walkHitProb θ i k * z ^ k) := by
  refine summable_of_sum_range_le (c := 1)
    (fun k => mul_nonneg (walkHitProb_nonneg hθ0 hθ1 i k) (pow_nonneg hz0 k)) fun N => ?_
  calc ∑ k ∈ Finset.range N, walkHitProb θ i k * z ^ k
      ≤ ∑ k ∈ Finset.range N, walkHitProb θ i k * 1 :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (pow_le_one₀ hz0 hz1) (walkHitProb_nonneg hθ0 hθ1 i k)
    _ = ∑ k ∈ Finset.range N, walkHitProb θ i k := by simp
    _ ≤ 1 := sum_walkHitProb_le_one hθ0 hθ1 i N

lemma walkGF_nonneg {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hz0 : 0 ≤ z) :
    0 ≤ walkGF θ z :=
  tsum_nonneg fun k => mul_nonneg (walkHitProb_nonneg hθ0 hθ1 1 k) (pow_nonneg hz0 k)

lemma walkGF_le_one {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    walkGF θ z ≤ 1 := by
  have hsumm := summable_walkHitProb_mul_pow hθ0 hθ1 hz0 hz1 1
  exact hsumm.tsum_le_of_sum_range_le fun N => by
    calc ∑ k ∈ Finset.range N, walkHitProb θ 1 k * z ^ k
        ≤ ∑ k ∈ Finset.range N, walkHitProb θ 1 k :=
          Finset.sum_le_sum fun k _ => by
            simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hz0 hz1)
              (walkHitProb_nonneg hθ0 hθ1 1 k)
      _ ≤ 1 := sum_walkHitProb_le_one hθ0 hθ1 1 N

lemma walkGF_zero (θ : ℝ) : walkGF θ 0 = 1 - θ := by
  unfold walkGF
  rw [tsum_eq_single 0]
  · simp [walkHitProb_one_zero]
  · intro k hk; simp [zero_pow hk]

/-- Generating function of `walkHitProb θ i k` equals `(walkGF θ z)^i`. -/
theorem tsum_walkHitProb_eq_pow {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    ∑' k : ℕ, walkHitProb θ i k * z ^ k = (walkGF θ z) ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, tsum_eq_single 0]
    · simp [walkHitProb, walkHitProbStep]
    · intro k hk
      have h0 : walkHitProb θ 0 k = 0 := by
        unfold walkHitProb
        cases k with
        | zero => exact absurd rfl hk
        | succ m =>
          have : 0 + 3 * (m + 1) = (3 * m + 2) + 1 := by omega
          rw [this]; rfl
      simp [h0]
  | succ i ih =>
    rw [pow_succ, ← ih]
    have hs1 := summable_walkHitProb_mul_pow hθ0 hθ1 hz0 hz1 i
    have hs2 := summable_walkHitProb_mul_pow hθ0 hθ1 hz0 hz1 1
    have hs1' : Summable (fun k : ℕ => ‖walkHitProb θ i k * z ^ k‖) :=
      hs1.congr fun k =>
        (Real.norm_of_nonneg
          (mul_nonneg (walkHitProb_nonneg hθ0 hθ1 i k) (pow_nonneg hz0 k))).symm
    have hs2' : Summable (fun k : ℕ => ‖walkHitProb θ 1 k * z ^ k‖) :=
      hs2.congr fun k =>
        (Real.norm_of_nonneg
          (mul_nonneg (walkHitProb_nonneg hθ0 hθ1 1 k) (pow_nonneg hz0 k))).symm
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1' hs2'
    rw [walkGF, hprod]
    refine tsum_congr fun k => ?_
    rw [walkHitProb_add θ i 1 k, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun a b => walkHitProb θ i a * z ^ a * (walkHitProb θ 1 b * z ^ b))]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk₁_le : k₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have hpow : z ^ k = z ^ k₁ * z ^ (k - k₁) := by rw [← pow_add, Nat.add_sub_of_le hk₁_le]
    rw [hpow]; ring

/-- Fundamental functional equation `G(z) = 1 - θ + θ z G(z)^3` for all `z ∈ [0, 1]`. -/
theorem walkGF_eq {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    walkGF θ z = 1 - θ + θ * z * (walkGF θ z) ^ 3 := by
  have hs1 := summable_walkHitProb_mul_pow hθ0 hθ1 hz0 hz1 1
  conv_lhs => unfold walkGF; rw [hs1.tsum_eq_zero_add]
  rw [pow_zero, mul_one, walkHitProb_one_zero]
  congr 1
  rw [← tsum_walkHitProb_eq_pow hθ0 hθ1 hz0 hz1 3, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [walkHitProb_one_succ, pow_succ]; ring

/-- Almost-sure termination of the contracted walk: `G(1) = 1` whenever `0 ≤ θ < 1/3`. -/
theorem walkGF_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 3) : walkGF θ 1 = 1 := by
  have hθ1 : θ ≤ 1 := by linarith
  have heq := walkGF_eq hθ0 hθ1 zero_le_one le_rfl
  have hnn := walkGF_nonneg hθ0 hθ1 zero_le_one
  have hle := walkGF_le_one hθ0 hθ1 zero_le_one le_rfl
  set g := walkGF θ 1
  have hfac : (1 - g) * (1 - θ * (1 + g + g ^ 2)) = 0 := by nlinarith
  have hpos : 0 < 1 - θ * (1 + g + g ^ 2) := by
    have : 1 + g + g ^ 2 ≤ 3 := by nlinarith
    nlinarith
  have h0 : 1 - g = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
  linarith

/-- Continuity and monotonicity of `G(z)` on `[0, 1]`, plus exact integral
`∫ z in 0..1, G(z) = 1 - θ / (2 (1 - θ))` via change of variables `w = G(z)`. -/
theorem integral_walkGF {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1 / 3) :
    ∫ z in (0 : ℝ)..1, walkGF θ z = 1 - θ / (2 * (1 - θ)) := by
  have hθ1 : θ ≤ 1 := by linarith
  -- Define `zOf w = (w - (1 - θ)) / (θ * w^3)` and `F w = (2 / w - 3(1 - θ) / (2 w^2)) / θ`.
  let zOf : ℝ → ℝ := fun w => (w - (1 - θ)) / (θ * w ^ 3)
  let F : ℝ → ℝ := fun w => (2 / w - 3 * (1 - θ) / (2 * w ^ 2)) / θ
  have h1θ_pos : 0 < 1 - θ := by linarith
  -- For `w ∈ [1 - θ, 1]`, `zOf w ∈ [0, 1]` and `zOf (G z) = z`.
  have hG_mem : ∀ z ∈ Set.Icc (0 : ℝ) 1, walkGF θ z ∈ Set.Icc (1 - θ) 1 := by
    intro z hz
    have hnn := walkGF_nonneg (le_of_lt hθ0) hθ1 hz.1
    have hle := walkGF_le_one (le_of_lt hθ0) hθ1 hz.1 hz.2
    have heq := walkGF_eq (le_of_lt hθ0) hθ1 hz.1 hz.2
    refine ⟨?_, hle⟩
    have : 0 ≤ θ * z * (walkGF θ z) ^ 3 :=
      mul_nonneg (mul_nonneg (le_of_lt hθ0) hz.1) (pow_nonneg hnn 3)
    linarith
  have hzOf_G : ∀ z ∈ Set.Icc (0 : ℝ) 1, zOf (walkGF θ z) = z := by
    intro z hz
    have heq := walkGF_eq (le_of_lt hθ0) hθ1 hz.1 hz.2
    have hwpos : 0 < walkGF θ z := lt_of_lt_of_le h1θ_pos (hG_mem z hz).1
    unfold zOf
    rw [div_eq_iff (by positivity)]
    linarith
  -- Derivative of `zOf` and `F` for `w > 0`:
  have hderiv_zOf : ∀ w : ℝ, 0 < w →
      HasDerivAt zOf ((3 * (1 - θ) - 2 * w) / (θ * w ^ 4)) w := by
    intro w hw
    have h1 : zOf = fun x => (1 / θ) * (x ^ (-2 : ℤ) - (1 - θ) * x ^ (-3 : ℤ)) := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [zOf]
      · simp only [zOf, zpow_neg, zpow_ofNat]
        field_simp [ne_of_gt hθ0, hx]
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (-2 : ℤ)) ((-2 : ℝ) * w ^ (-3 : ℤ)) w := by
      simpa using hasDerivAt_zpow (-2 : ℤ) w (Or.inl (ne_of_gt hw))
    have hd2 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℤ)) ((-3 : ℝ) * w ^ (-4 : ℤ)) w := by
      simpa using hasDerivAt_zpow (-3 : ℤ) w (Or.inl (ne_of_gt hw))
    have hd := (hd1.sub (hd2.const_mul (1 - θ))).const_mul (1 / θ)
    have heq_f : ∀ᶠ x in 𝓝 w,
        zOf x = (1 / θ) * (x ^ (-2 : ℤ) - (1 - θ) * x ^ (-3 : ℤ)) :=
      Filter.Eventually.of_forall fun x => congrFun h1 x
    refine (hd.congr_of_eventuallyEq heq_f).congr_deriv ?_
    simp only [zpow_neg, zpow_ofNat]
    field_simp [ne_of_gt hθ0, ne_of_gt hw]
    ring
  have hderiv_F : ∀ w : ℝ, 0 < w →
      HasDerivAt F (w * ((3 * (1 - θ) - 2 * w) / (θ * w ^ 4))) w := by
    intro w hw
    have h1 : F =
        fun x => (1 / θ) * (2 * x ^ (-1 : ℤ) - (3 * (1 - θ) / 2) * x ^ (-2 : ℤ)) := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [F]
      · simp only [F, zpow_neg, zpow_ofNat]
        field_simp [ne_of_gt hθ0, hx]
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (-1 : ℤ)) ((-1 : ℝ) * w ^ (-2 : ℤ)) w := by
      simpa using hasDerivAt_zpow (-1 : ℤ) w (Or.inl (ne_of_gt hw))
    have hd2 : HasDerivAt (fun x : ℝ => x ^ (-2 : ℤ)) ((-2 : ℝ) * w ^ (-3 : ℤ)) w := by
      simpa using hasDerivAt_zpow (-2 : ℤ) w (Or.inl (ne_of_gt hw))
    have hd := ((hd1.const_mul 2).sub (hd2.const_mul (3 * (1 - θ) / 2))).const_mul (1 / θ)
    have heq_f : ∀ᶠ x in 𝓝 w,
        F x = (1 / θ) * (2 * x ^ (-1 : ℤ) - (3 * (1 - θ) / 2) * x ^ (-2 : ℤ)) :=
      Filter.Eventually.of_forall fun x => congrFun h1 x
    refine (hd.congr_of_eventuallyEq heq_f).congr_deriv ?_
    simp only [zpow_neg, zpow_ofNat]
    field_simp [ne_of_gt hθ0, ne_of_gt hw]
    ring
  -- `zOf` is strictly increasing on `[1 - θ, 1]` and maps `[1 - θ, 1]` onto `[0, 1]`,
  -- so injectivity yields `G(zOf w) = w` for all `w ∈ [1 - θ, 1]`.
  have hzOf_deriv_pos :
      ∀ w ∈ Set.Icc (1 - θ) 1, 0 < (3 * (1 - θ) - 2 * w) / (θ * w ^ 4) := by
    intro w hw
    have hwpos : 0 < w := lt_of_lt_of_le h1θ_pos hw.1
    have hnum : 0 < 3 * (1 - θ) - 2 * w := by linarith [hw.2]
    positivity
  have hzOf_strictMono : StrictMonoOn zOf (Set.Icc (1 - θ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · refine fun w hw =>
        (hderiv_zOf w (lt_of_lt_of_le h1θ_pos hw.1)).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hmem : w ∈ Set.Icc (1 - θ) 1 := Set.Ioo_subset_Icc_self hw
      rw [(hderiv_zOf w (lt_of_lt_of_le h1θ_pos hmem.1)).deriv]
      exact hzOf_deriv_pos w hmem
  have hzOf_1θ : zOf (1 - θ) = 0 := by simp [zOf]
  have hzOf_1 : zOf 1 = 1 := by simp [zOf, div_self (ne_of_gt hθ0)]
  have hG_zOf : ∀ w ∈ Set.Icc (1 - θ) 1, walkGF θ (zOf w) = w := by
    intro w hw
    have hz_mem : zOf w ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hzOf_1θ]
        exact hzOf_strictMono.monotoneOn ⟨le_rfl, by linarith⟩ hw hw.1
      · rw [← hzOf_1]
        exact hzOf_strictMono.monotoneOn hw ⟨by linarith, le_rfl⟩ hw.2
    have hGw := hG_mem (zOf w) hz_mem
    have heq := hzOf_G (zOf w) hz_mem
    exact hzOf_strictMono.injOn hGw hw heq
  -- Apply `intervalIntegral.integral_comp_mul_deriv'` on `[1 - θ, 1]` with `f = zOf` and `g = G`.
  have hcont_zOf' : ContinuousOn (fun w => (3 * (1 - θ) - 2 * w) / (θ * w ^ 4))
      (Set.uIcc (1 - θ) 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    have hwpos : 0 < w := lt_of_lt_of_le h1θ_pos hw.1
    positivity
  have hcont_G : ContinuousOn (walkGF θ) (zOf '' Set.uIcc (1 - θ) 1) := by
    -- `walkGF θ` is continuous on `[0, 1]` as a uniform limit of partial sums.
    have hunif : TendstoUniformlyOn
        (fun N z => ∑ k ∈ Finset.range N, walkHitProb θ 1 k * z ^ k)
        (walkGF θ) atTop (Set.Icc (0 : ℝ) 1) := by
      refine tendstoUniformlyOn_tsum_nat (u := fun k => walkHitProb θ 1 k)
        (by simpa using summable_walkHitProb_mul_pow (le_of_lt hθ0) hθ1 zero_le_one le_rfl 1)
        fun k z hz => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k)
        (pow_nonneg hz.1 k))]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hz.1 hz.2)
        (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k)
    have hcont_Icc : ContinuousOn (walkGF θ) (Set.Icc (0 : ℝ) 1) :=
      hunif.continuousOn (Filter.Eventually.of_forall fun N =>
        (by fun_prop : Continuous _).continuousOn).frequently
    refine hcont_Icc.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [Set.uIcc_of_le (by linarith)] at hw
    refine ⟨?_, ?_⟩
    · rw [← hzOf_1θ]; exact hzOf_strictMono.monotoneOn ⟨le_rfl, by linarith⟩ hw hw.1
    · rw [← hzOf_1]; exact hzOf_strictMono.monotoneOn hw ⟨by linarith, le_rfl⟩ hw.2
  have hle1 : 1 - θ ≤ 1 := by linarith
  have hsub_int := intervalIntegral.integral_comp_mul_deriv'
    (f := zOf) (f' := fun w => (3 * (1 - θ) - 2 * w) / (θ * w ^ 4)) (g := walkGF θ)
    (a := 1 - θ) (b := 1)
    (fun w hw => hderiv_zOf w (lt_of_lt_of_le h1θ_pos (Set.uIcc_of_le hle1 ▸ hw).1))
    hcont_zOf' hcont_G
  dsimp only [Function.comp_apply] at hsub_int
  rw [hzOf_1θ, hzOf_1] at hsub_int
  rw [← hsub_int]
  have hcongr : ∫ w in (1 - θ)..1, walkGF θ (zOf w) * ((3 * (1 - θ) - 2 * w) / (θ * w ^ 4)) =
      ∫ w in (1 - θ)..1, w * ((3 * (1 - θ) - 2 * w) / (θ * w ^ 4)) := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hle1] at hw
    rw [hG_zOf w hw]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun w => w * ((3 * (1 - θ) - 2 * w) / (θ * w ^ 4)))
    (a := 1 - θ) (b := 1)
    (fun w hw => hderiv_F w (lt_of_lt_of_le h1θ_pos (Set.uIcc_of_le hle1 ▸ hw).1))
    ((continuousOn_id.mul hcont_zOf').intervalIntegrable)
  rw [hftc]
  simp only [F]
  field_simp [ne_of_gt hθ0, ne_of_gt h1θ_pos]
  ring

/-- Term-by-term integration: `∑' k, walkHitProb θ 1 k / (k + 1) = 1 - θ / (2(1 - θ))`. -/
theorem tsum_walkHitProb_one_div {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1 / 3) :
    ∑' k : ℕ, walkHitProb θ 1 k / ((k : ℝ) + 1) = 1 - θ / (2 * (1 - θ)) := by
  have hθ1 : θ ≤ 1 := by linarith
  have hsumm_div : Summable (fun k : ℕ => walkHitProb θ 1 k / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun k => div_nonneg (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k) (by positivity))
      (fun k => div_le_self (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k) (by linarith))
      (by simpa using summable_walkHitProb_mul_pow (le_of_lt hθ0) hθ1 zero_le_one le_rfl 1)
  have htend_rhs :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, walkHitProb θ 1 k / ((k : ℝ) + 1))
        atTop (𝓝 (∑' k : ℕ, walkHitProb θ 1 k / ((k : ℝ) + 1))) :=
    hsumm_div.hasSum.tendsto_sum_nat
  have htend_int : Tendsto (fun N : ℕ =>
      ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.range N, walkHitProb θ 1 k * z ^ k)
      atTop (𝓝 (∫ z in (0 : ℝ)..1, walkGF θ z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall fun N => (by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun z hz => ?_)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun z hz => ?_)
    · rw [Set.uIoc_of_le zero_le_one] at hz
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, walkHitProb θ 1 k * z ^ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k)
          (pow_nonneg (le_of_lt hz.1) k)
      rw [Real.norm_of_nonneg hnn]
      calc ∑ k ∈ Finset.range N, walkHitProb θ 1 k * z ^ k
          ≤ ∑ k ∈ Finset.range N, walkHitProb θ 1 k := Finset.sum_le_sum fun k _ => by
            simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hz.1) hz.2)
              (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k)
        _ ≤ 1 := sum_walkHitProb_le_one (le_of_lt hθ0) hθ1 1 N
    · rw [Set.uIoc_of_le zero_le_one] at hz
      exact (summable_walkHitProb_mul_pow (le_of_lt hθ0) hθ1 (le_of_lt hz.1) hz.2 1
        ).hasSum.tendsto_sum_nat
  have hint_eq : ∀ N : ℕ,
      (∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.range N, walkHitProb θ 1 k * z ^ k) =
      ∑ k ∈ Finset.range N, walkHitProb θ 1 k / ((k : ℝ) + 1) := by
    intro N
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      Continuous.intervalIntegrable (by fun_prop) 0 1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  simp_rw [hint_eq] at htend_int
  rw [tendsto_nhds_unique htend_rhs htend_int, integral_walkGF hθ0 hθ]

/-- Term-by-term integration for the `i = 3` walk:
`∑' k, walkHitProb θ 3 k / (k + 2) = (1 - 2 θ) / (2 (1 - θ))`. -/
theorem tsum_walkHitProb_three_div {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1 / 3) :
    ∑' k : ℕ, walkHitProb θ 3 k / ((k : ℝ) + 2) = (1 - 2 * θ) / (2 * (1 - θ)) := by
  have hθ1 : θ ≤ 1 := by linarith
  have hsumm_one : Summable (fun k : ℕ => walkHitProb θ 1 k / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun k => div_nonneg (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k) (by positivity))
      (fun k => div_le_self (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k) (by linarith))
      (by simpa using summable_walkHitProb_mul_pow (le_of_lt hθ0) hθ1 zero_le_one le_rfl 1)
  have htsum := tsum_walkHitProb_one_div hθ0 hθ
  rw [hsumm_one.tsum_eq_zero_add] at htsum
  simp only [Nat.cast_zero, zero_add, div_one, walkHitProb_one_zero] at htsum
  have hshift : ∑' k : ℕ, walkHitProb θ 1 (k + 1) / (((k + 1 : ℕ) : ℝ) + 1) =
      θ * ∑' k : ℕ, walkHitProb θ 3 k / ((k : ℝ) + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [walkHitProb_one_succ]; push_cast; ring
  rw [hshift] at htsum
  have h1θ : (1 - θ : ℝ) ≠ 0 := by linarith
  have hθne : θ ≠ 0 := ne_of_gt hθ0
  have hval : θ * ∑' k : ℕ, walkHitProb θ 3 k / ((k : ℝ) + 2) =
      1 - θ / (2 * (1 - θ)) - (1 - θ) := by linarith
  have hsol : ∑' k : ℕ, walkHitProb θ 3 k / ((k : ℝ) + 2) =
      (1 - θ / (2 * (1 - θ)) - (1 - θ)) / θ := by
    rw [eq_div_iff hθne, mul_comm]; exact hval
  rw [hsol]
  field_simp [hθne, h1θ]
  ring

/-- Harmonic sum `H(k) = ∑_{r=1}^k 1 / r`. -/
@[expose] noncomputable def harmonicReal (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1)

/-- Integral bound for `1 + θ M = (1 / θ) ∫_0^1 (1 - G(z)) / (1 - z) dz`, showing
`M < 74 / 25` whenever `0 < θ < 9 / 40` (Section 6.3.2, `main.tex:2787-2792`). -/
theorem harmonic_walkHitProb_bound {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 9 / 40) :
    (1 / θ) * (∑' k : ℕ, walkHitProb θ 1 k * harmonicReal k) < 1 + θ * (74 / 25 : ℝ) := by
  have hθ13 : θ < 1 / 3 := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  -- First prove pointwise on `[0, 1)`:
  -- `(1 - G(z)) / (1 - z) = θ / (1 - θ z (1 + G(z) + G(z)^2)) ≤ θ / (1 - 3 θ z)`.
  have hpoint : ∀ z : ℝ, 0 ≤ z → z < 1 →
      (1 - walkGF θ z) / (1 - z) ≤ θ / (1 - 3 * θ * z) := by
    intro z hz0 hz1
    have hGeq := walkGF_eq (le_of_lt hθ0) hθ1 hz0 (le_of_lt hz1)
    have hGnn := walkGF_nonneg (le_of_lt hθ0) hθ1 hz0
    have hGle := walkGF_le_one (le_of_lt hθ0) hθ1 hz0 (le_of_lt hz1)
    have hden_pos : 0 < 1 - θ * z * (1 + walkGF θ z + (walkGF θ z) ^ 2) := by
      have : 1 + walkGF θ z + (walkGF θ z) ^ 2 ≤ 3 := by nlinarith
      nlinarith
    have h3pos : 0 < 1 - 3 * θ * z := by nlinarith
    have hid : (1 - walkGF θ z) * (1 - θ * z * (1 + walkGF θ z + (walkGF θ z) ^ 2)) =
        θ * (1 - z) := by nlinarith
    have hdiv : (1 - walkGF θ z) / (1 - z) =
        θ / (1 - θ * z * (1 + walkGF θ z + (walkGF θ z) ^ 2)) := by
      rw [div_eq_div_iff (by linarith) (ne_of_gt hden_pos)]
      exact hid
    rw [hdiv]
    refine div_le_div_of_nonneg_left (le_of_lt hθ0) h3pos ?_
    have h3 : 1 + walkGF θ z + (walkGF θ z) ^ 2 ≤ 3 := by nlinarith
    have hmul : θ * z * (1 + walkGF θ z + (walkGF θ z) ^ 2) ≤ θ * z * 3 :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt hθ0) hz0)
    linarith
  -- Second, express `∑_{k < N} a_k H(k)` as `∫_0^1 (∑_{k < N} a_k (1 - z^k) / (1 - z)) dz`
  -- where `(1 - z^k) / (1 - z) = ∑_{r < k} z^r`.
  have hint_partial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, walkHitProb θ 1 k * harmonicReal k ≤
      ∫ z in (0 : ℝ)..1, θ / (1 - 3 * θ * z) := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, walkHitProb θ 1 k * harmonicReal k =
        ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.range N,
          walkHitProb θ 1 k * (∑ r ∈ Finset.range k, z ^ r) := by
      rw [intervalIntegral.integral_finsetSum fun k _ =>
        Continuous.intervalIntegrable (by fun_prop) 0 1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun r _ =>
          Continuous.intervalIntegrable (by fun_prop) 0 1]
      congr 1
      unfold harmonicReal
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_pow]; simp
    rw [h1]
    have hle_lt : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        ∑ k ∈ Finset.range N, walkHitProb θ 1 k * (∑ r ∈ Finset.range k, x ^ r) ≤
        θ / (1 - 3 * θ * x) := by
      intro x hx
      have hgeom_sum : ∀ k : ℕ,
          (1 - x) * (∑ r ∈ Finset.range k, x ^ r) = 1 - x ^ k := fun k => by
        rw [mul_comm, geom_sum_mul_neg]
      have hsum_le :
          ∑ k ∈ Finset.range N, walkHitProb θ 1 k * (1 - x ^ k) ≤ 1 - walkGF θ x := by
        have h1G := walkGF_one (le_of_lt hθ0) hθ13
        have hs1 := summable_walkHitProb_mul_pow (le_of_lt hθ0) hθ1 zero_le_one le_rfl 1
        have hsx := summable_walkHitProb_mul_pow (le_of_lt hθ0) hθ1 hx.1 (le_of_lt hx.2) 1
        have hdiff : 1 - walkGF θ x = ∑' k : ℕ, walkHitProb θ 1 k * (1 - x ^ k) := by
          conv_lhs => rw [← h1G]
          unfold walkGF
          simp only [one_pow, mul_one] at hs1 ⊢
          rw [← hs1.tsum_sub hsx]
          exact tsum_congr fun k => by ring
        rw [hdiff]
        exact Summable.sum_le_tsum (Finset.range N)
          (fun k _ => mul_nonneg (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k)
            (sub_nonneg.mpr (pow_le_one₀ hx.1 (le_of_lt hx.2))))
          (by
            have : (fun k => walkHitProb θ 1 k * (1 - x ^ k)) =
                (fun k => walkHitProb θ 1 k * 1 ^ k - walkHitProb θ 1 k * x ^ k) := by
              ext k; ring
            rw [this]; exact hs1.sub hsx)
      have hdiv_le :
          ∑ k ∈ Finset.range N, walkHitProb θ 1 k * (∑ r ∈ Finset.range k, x ^ r) ≤
          (1 - walkGF θ x) / (1 - x) := by
        rw [le_div_iff₀ (sub_pos.mpr hx.2), Finset.sum_mul]
        calc ∑ k ∈ Finset.range N,
              walkHitProb θ 1 k * (∑ r ∈ Finset.range k, x ^ r) * (1 - x)
            = ∑ k ∈ Finset.range N, walkHitProb θ 1 k * (1 - x ^ k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_assoc, mul_comm _ (1 - x), hgeom_sum k]
          _ ≤ 1 - walkGF θ x := hsum_le
      exact hdiv_le.trans (hpoint x hx.1 hx.2)
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => by
        rw [Set.uIcc_of_le zero_le_one] at hz; nlinarith [hz.1, hz.2]).intervalIntegrable) ?_
    intro z hz
    by_cases hz1 : z = 1
    · -- Extend the `[0, 1)` bound to `z = 1` by continuity of both sides.
      subst hz1
      have hcontL : ContinuousAt (fun x : ℝ => ∑ k ∈ Finset.range N,
          walkHitProb θ 1 k * (∑ r ∈ Finset.range k, x ^ r)) 1 := by fun_prop
      have hcontR : ContinuousAt (fun x : ℝ => θ / (1 - 3 * θ * x)) 1 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by nlinarith)
      have hseq : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Set.Ico (0 : ℝ) 1 := fun n => by
        constructor
        · have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      have htend0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_
        push_cast
        ring
      have htend : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend0
      exact le_of_tendsto_of_tendsto (hcontL.tendsto.comp htend) (hcontR.tendsto.comp htend)
        (Filter.Eventually.of_forall fun n => hle_lt _ (hseq n))
    · exact hle_lt z ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩
  -- Take supremum over `N` and evaluate the 10-term polynomial upper bound for
  -- `∫_0^1 dz / (1 - 3θz)`.
  have hsumm_H : Summable (fun k : ℕ => walkHitProb θ 1 k * harmonicReal k) :=
    summable_of_sum_range_le
      (fun k => mul_nonneg (walkHitProb_nonneg (le_of_lt hθ0) hθ1 1 k)
        (Finset.sum_nonneg fun _ _ => by positivity))
      hint_partial
  have htsum_le : ∑' k : ℕ, walkHitProb θ 1 k * harmonicReal k ≤
      ∫ z in (0 : ℝ)..1, θ / (1 - 3 * θ * z) :=
    hsumm_H.tsum_le_of_sum_range_le hint_partial
  -- Expand `1 / (1 - 3θz) = ∑_{m < 10} (3θz)^m + (3θz)^10 / (1 - 3θz)` on `[0, 1]`.
  have hpoly_int : (1 / θ) * (∫ z in (0 : ℝ)..1, θ / (1 - 3 * θ * z)) ≤
      (∑ m ∈ Finset.range 10, (3 * θ) ^ m / ((m : ℝ) + 1)) +
      (3 * θ) ^ 10 / (11 * (1 - 3 * θ)) := by
    have hpull : (1 / θ) * (∫ z in (0 : ℝ)..1, θ / (1 - 3 * θ * z)) =
        ∫ z in (0 : ℝ)..1, (1 : ℝ) / (1 - 3 * θ * z) := by
      have hfac : ∀ z : ℝ, θ / (1 - 3 * θ * z) = θ * ((1 : ℝ) / (1 - 3 * θ * z)) :=
        fun z => by ring
      simp_rw [hfac]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, one_div_mul_cancel (ne_of_gt hθ0),
        one_mul]
    rw [hpull]
    have hupper : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        (1 : ℝ) / (1 - 3 * θ * z) ≤
        (∑ m ∈ Finset.range 10, (3 * θ) ^ m * z ^ m) +
          ((3 * θ) ^ 10 / (1 - 3 * θ)) * z ^ 10 := by
      intro z hz
      have hden_pos : 0 < 1 - 3 * θ * z := by nlinarith [hz.1, hz.2]
      have hden1_pos : 0 < 1 - 3 * θ := by linarith
      have hgeom : (1 - 3 * θ * z) * (∑ m ∈ Finset.range 10, (3 * θ * z) ^ m) =
          1 - (3 * θ * z) ^ 10 := by
        rw [mul_comm, geom_sum_mul_neg]
      have hexact : (1 : ℝ) / (1 - 3 * θ * z) =
          (∑ m ∈ Finset.range 10, (3 * θ) ^ m * z ^ m) +
            (3 * θ) ^ 10 * z ^ 10 / (1 - 3 * θ * z) := by
        have hpow_eq : ∑ m ∈ Finset.range 10, (3 * θ * z) ^ m =
            ∑ m ∈ Finset.range 10, (3 * θ) ^ m * z ^ m :=
          Finset.sum_congr rfl fun m _ => mul_pow _ _ _
        rw [← hpow_eq, eq_comm, add_div' _ _ _ (ne_of_gt hden_pos)]
        rw [div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hden_pos)]
        have h10 : (3 * θ) ^ 10 * z ^ 10 = (3 * θ * z) ^ 10 := (mul_pow _ _ _).symm
        rw [h10, mul_comm (∑ m ∈ Finset.range 10, (3 * θ * z) ^ m), hgeom]
        ring
      rw [hexact]
      have hden_ge : 1 - 3 * θ ≤ 1 - 3 * θ * z := by nlinarith [hz.1, hz.2]
      have htail : (3 * θ) ^ 10 * z ^ 10 / (1 - 3 * θ * z) ≤
          ((3 * θ) ^ 10 / (1 - 3 * θ)) * z ^ 10 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (pow_nonneg hz.1 10))
          hden1_pos hden_ge
      linarith
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => by
        rw [Set.uIcc_of_le zero_le_one] at hz; nlinarith [hz.1, hz.2]).intervalIntegrable)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) hupper
    refine hint_le.trans_eq ?_
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_finsetSum fun m _ =>
        Continuous.intervalIntegrable (by fun_prop) 0 1,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (by norm_num : 10 + 1 ≠ 0), one_pow, sub_zero, Nat.cast_ofNat]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    · rw [div_mul_div_comm, mul_one,
        show (1 - 3 * θ) * ((10 : ℝ) + 1) = 11 * (1 - 3 * θ) by ring]
  -- Evaluate the polynomial bound at `θ < 9/40` (`3θ < 27/40`) and prove `< 1 + (74/25) θ`.
  have hnum : (∑ m ∈ Finset.range 10, (3 * θ) ^ m / ((m : ℝ) + 1)) +
      (3 * θ) ^ 10 / (11 * (1 - 3 * θ)) < 1 + θ * (74 / 25 : ℝ) := by
    -- Split off `m = 0` (`1`) and factor out `θ` from `m = 1..9` and `m = 10`.
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one]
    have hθ_le : θ ≤ 9 / 40 := le_of_lt hθ
    have hrem : (∑ m ∈ Finset.range 9, (3 * θ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) + 1)) +
        (3 * θ) ^ 10 / (11 * (1 - 3 * θ)) ≤
        θ * ((∑ m ∈ Finset.range 9,
            3 * (3 * (9 / 40 : ℝ)) ^ m / (((m + 1 : ℕ) : ℝ) + 1)) +
          3 * (3 * (9 / 40 : ℝ)) ^ 9 / (11 * (1 - 3 * (9 / 40 : ℝ)))) := by
      rw [mul_add, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun m _ => ?_) ?_
      · rw [pow_succ']
        have hpow : (3 * θ) ^ m ≤ (3 * (9 / 40 : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
        have h1 : 3 * θ * (3 * θ) ^ m / (((m + 1 : ℕ) : ℝ) + 1) =
            θ * (3 * (3 * θ) ^ m / (((m + 1 : ℕ) : ℝ) + 1)) := by ring
        rw [h1]
        gcongr
      · have hpow : (3 * θ) ^ 9 ≤ (3 * (9 / 40 : ℝ)) ^ 9 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 9
        have hden : 11 * (1 - 3 * (9 / 40 : ℝ)) ≤ 11 * (1 - 3 * θ) := by linarith
        have h1 : (3 * θ) ^ 10 / (11 * (1 - 3 * θ)) =
            θ * (3 * (3 * θ) ^ 9 / (11 * (1 - 3 * θ))) := by rw [pow_succ']; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hθ0)
        exact div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
    have hconst_lt :
        (∑ m ∈ Finset.range 9, 3 * (3 * (9 / 40 : ℝ)) ^ m / (((m + 1 : ℕ) : ℝ) + 1)) +
          3 * (3 * (9 / 40 : ℝ)) ^ 9 / (11 * (1 - 3 * (9 / 40 : ℝ))) < 74 / 25 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have hmul_lt := mul_lt_mul_of_pos_left hconst_lt hθ0
    linarith
  have hstep1 : (1 / θ) * (∑' k : ℕ, walkHitProb θ 1 k * harmonicReal k) ≤
      (1 / θ) * (∫ z in (0 : ℝ)..1, θ / (1 - 3 * θ * z)) :=
    mul_le_mul_of_nonneg_left htsum_le (by positivity)
  exact lt_of_le_of_lt (hstep1.trans hpoly_int) hnum

end ContractedWalk

/-! ### 3. Algorithm 6 (`ReciprocalTest`) and Lemma 19 (`lem:samp-reciprocal-test`) -/

section ReciprocalTestLemma

/-- Exact return-`0` probability of `ReciprocalTest(𝒪)` for parameter `B ∈ (0, 1]`. -/
@[expose] noncomputable def reciprocalTestProbZero (B : ℝ) : ℝ :=
  if B = 1 then 1 / 2
  else
    let u := coinProbOne B
    let θ := contractedTheta u
    (1 / 2 : ℝ) *
      ((1 - u) * (∑' k : ℕ, walkHitProb θ 1 k / ((k : ℝ) + 1)) +
       u * (∑' k : ℕ, walkHitProb θ 3 k / ((k : ℝ) + 2)))

/-- Exact return-`1` probability of `ReciprocalTest(𝒪)`. -/
@[expose] noncomputable def reciprocalTestProbOne (B : ℝ) : ℝ :=
  1 - reciprocalTestProbZero B

/-- Exact expected oracle calls made by `ReciprocalTest(𝒪)` (via the contracted-walk formula in
`main.tex:2797-2799`, with `M` defined by `1 + θ M = (1 / θ) ∑_k a_k H(k)`). -/
@[expose] noncomputable def reciprocalTestExpectedCalls (B : ℝ) : ℝ :=
  if B = 1 then 2
  else
    let u := coinProbOne B
    let θ := contractedTheta u
    let M := ((1 / θ) * (∑' k : ℕ, walkHitProb θ 1 k * harmonicReal k) - 1) / θ
    (1 - u + ((1 - u ^ 2) / (1 - u + u ^ 2)) * (1 - u + (u / (1 - u + u ^ 2)) * M)) / B

/-- **Lemma 19 (`lem:samp-reciprocal-test`, Correctness & Expected Oracle Calls)**:
for any oracle `𝒪` with `Pr[𝒪() = 0] = B` satisfying `exp(-3/10) ≤ B ≤ 1`:
1. `ReciprocalTest(𝒪)` returns `1` with exact probability `1 / (2 B)` (in `[1/2, 1)`).
2. `ReciprocalTest(𝒪)` makes at most `3 / B` expected calls to `𝒪`. -/
theorem reciprocalTest_correctness_and_calls {B : ℝ}
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B) (hB1 : B ≤ 1) :
    reciprocalTestProbOne B = 1 / (2 * B) ∧
    reciprocalTestExpectedCalls B ≤ 3 / B := by
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  by_cases hBeq : B = 1
  · subst hBeq
    simp only [reciprocalTestProbOne, reciprocalTestProbZero, reciprocalTestExpectedCalls, ite_true]
    constructor <;> norm_num
  have hBlt : B < 1 := lt_of_le_of_ne hB1 hBeq
  set u := coinProbOne B
  set θ := contractedTheta u
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu_lt : u < 33 / 80 := coinProbOne_lt_33_div_80 hBlo hB1
  have hθ0 : 0 < θ := div_pos (pow_pos hu0 2) (by nlinarith)
  have hθ_lt : θ < 9 / 40 := contractedTheta_lt_9_div_40 (le_of_lt hu0) hu_lt
  have hθ13 : θ < 1 / 3 := by linarith
  have hden_pos : 0 < 1 - u + u ^ 2 := by nlinarith
  have h1θ_eq : 1 - θ = (1 - u) / (1 - u + u ^ 2) := by
    simp only [θ, contractedTheta]
    field_simp [ne_of_gt hden_pos]; ring
  have hB_eq : B = 2 * (1 - u) / (2 - u) := B_eq_of_coinProbOne hB1
  -- Part 1: Exact acceptance probability `1 / (2 B)`.
  have hprob : reciprocalTestProbOne B = 1 / (2 * B) := by
    unfold reciprocalTestProbOne reciprocalTestProbZero
    simp only [hBeq, ↓reduceIte]
    change 1 - (1 / 2 : ℝ) *
      ((1 - u) * (∑' k : ℕ, walkHitProb θ 1 k / ((k : ℝ) + 1)) +
       u * (∑' k : ℕ, walkHitProb θ 3 k / ((k : ℝ) + 2))) = 1 / (2 * B)
    rw [tsum_walkHitProb_one_div hθ0 hθ13, tsum_walkHitProb_three_div hθ0 hθ13]
    have h1u_ne : 1 - u ≠ 0 := by linarith
    have h2u_ne : 2 - u ≠ 0 := by linarith
    rw [hB_eq, h1θ_eq]
    have hθ_def : θ = u ^ 2 / (1 - u + u ^ 2) := rfl
    rw [hθ_def]
    field_simp [ne_of_gt hden_pos, h1u_ne, h2u_ne]
    ring
  -- Part 2: Expected calls `≤ 3 / B`.
  have hcalls : reciprocalTestExpectedCalls B ≤ 3 / B := by
    unfold reciprocalTestExpectedCalls
    simp only [hBeq, ↓reduceIte]
    set M := ((1 / θ) * (∑' k : ℕ, walkHitProb θ 1 k * harmonicReal k) - 1) / θ
    change (1 - u + ((1 - u ^ 2) / (1 - u + u ^ 2)) *
      (1 - u + (u / (1 - u + u ^ 2)) * M)) / B ≤ 3 / B
    have hM_lt : M < 74 / 25 := by
      have hhb := harmonic_walkHitProb_bound hθ0 hθ_lt
      rw [div_lt_iff₀ hθ0]
      linarith
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hBpos)
    have h1 : 1 - u + ((1 - u ^ 2) / (1 - u + u ^ 2)) *
          (1 - u + (u / (1 - u + u ^ 2)) * M) ≤
        1 - u + ((1 - u ^ 2) / (1 - u + u ^ 2)) *
          (1 - u + (u / (1 - u + u ^ 2)) * (74 / 25)) := by
      have hcoef1 : 0 ≤ (1 - u ^ 2) / (1 - u + u ^ 2) :=
        div_nonneg (by nlinarith) (le_of_lt hden_pos)
      have hcoef2 : 0 ≤ u / (1 - u + u ^ 2) :=
        div_nonneg (le_of_lt hu0) (le_of_lt hden_pos)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hM_lt) hcoef2)) hcoef1)
    -- Show the upper bound `< 3` on `u ∈ [0, 33/80]` by clearing `(1 - u + u^2)^2 > 0`.
    have h2 : 1 - u + ((1 - u ^ 2) / (1 - u + u ^ 2)) *
        (1 - u + (u / (1 - u + u ^ 2)) * (74 / 25)) < 3 := by
      have hden2 : 0 < (1 - u + u ^ 2) ^ 2 := pow_pos hden_pos 2
      have hclear : (1 - u + ((1 - u ^ 2) / (1 - u + u ^ 2)) *
          (1 - u + (u / (1 - u + u ^ 2)) * (74 / 25))) * (1 - u + u ^ 2) ^ 2 =
          (1 - u) * (1 - u + u ^ 2) ^ 2 + (1 - u ^ 2) * (1 - u) * (1 - u + u ^ 2) +
          (74 / 25 : ℝ) * (1 - u ^ 2) * u := by
        field_simp [ne_of_gt hden_pos]
        ring
      suffices hpoly :
          (1 - u) * (1 - u + u ^ 2) ^ 2 + (1 - u ^ 2) * (1 - u) * (1 - u + u ^ 2) +
          (74 / 25 : ℝ) * (1 - u ^ 2) * u < 3 * (1 - u + u ^ 2) ^ 2 by
        nlinarith
      -- `P(u) = 1 - (99/25) u + 3 u^2 + (24/25) u^3 + 2 u^4` is strictly convex on `[0, ∞)`
      -- with `P(33/80) > 0` and `P'(33/80) < 0`. Expanding in `d = 33/80 - u > 0` proves `P > 0`.
      have hdiff_eq :
          3 * (1 - u + u ^ 2) ^ 2 -
            ((1 - u) * (1 - u + u ^ 2) ^ 2 + (1 - u ^ 2) * (1 - u) * (1 - u + u ^ 2) +
              (74 / 25 : ℝ) * (1 - u ^ 2) * u) =
          1 - (99 / 25 : ℝ) * u + 3 * u ^ 2 + (24 / 25 : ℝ) * u ^ 3 + 2 * u ^ 4 := by ring
      have hpos_poly :
          0 < 1 - (99 / 25 : ℝ) * u + 3 * u ^ 2 + (24 / 25 : ℝ) * u ^ 3 + 2 * u ^ 4 := by
        set d := (33 / 80 : ℝ) - u with hd_def
        have hd_pos : 0 < d := by linarith
        have hu_sub : u = 33 / 80 - d := by linarith
        rw [hu_sub]
        have hconv :
            1 - (99 / 25 : ℝ) * (33 / 80 - d) + 3 * (33 / 80 - d) ^ 2 +
              (24 / 25 : ℝ) * (33 / 80 - d) ^ 3 + 2 * (33 / 80 - d) ^ 4 =
            (1 - (99 / 25 : ℝ) * (33 / 80) + 3 * (33 / 80) ^ 2 +
              (24 / 25 : ℝ) * (33 / 80) ^ 3 + 2 * (33 / 80) ^ 4) +
            d * ((99 / 25 : ℝ) - 6 * (33 / 80) - (72 / 25 : ℝ) * (33 / 80) ^ 2 -
              8 * (33 / 80) ^ 3) +
            d ^ 2 * (3 + (72 / 25 : ℝ) * (33 / 80) + 12 * (33 / 80) ^ 2 -
              ((24 / 25 : ℝ) + 8 * (33 / 80)) * d + 2 * d ^ 2) := by ring
        rw [hconv]
        have hc0 : (0 : ℝ) < 1 - (99 / 25 : ℝ) * (33 / 80) + 3 * (33 / 80) ^ 2 +
            (24 / 25 : ℝ) * (33 / 80) ^ 3 + 2 * (33 / 80) ^ 4 := by norm_num
        have hc1 : (0 : ℝ) < (99 / 25 : ℝ) - 6 * (33 / 80) - (72 / 25 : ℝ) * (33 / 80) ^ 2 -
            8 * (33 / 80) ^ 3 := by norm_num
        have hd_lt : d ≤ 33 / 80 := by linarith
        have hc2 : (0 : ℝ) ≤ 3 + (72 / 25 : ℝ) * (33 / 80) + 12 * (33 / 80) ^ 2 -
            ((24 / 25 : ℝ) + 8 * (33 / 80)) * d + 2 * d ^ 2 := by nlinarith
        nlinarith
      linarith
    linarith
  exact ⟨hprob, hcalls⟩

/-- Output distribution `PMF Bool` of Algorithm 6 (`ReciprocalTest(𝒪)`): returns `true` (`1`)
with exact probability `1 / (2 B)`. -/
noncomputable def reciprocalTestPMF (B : ℝ) (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B)
    (hB1 : B ≤ 1) : PMF Bool :=
  have _ : B ≤ 1 := hB1
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hhalf : (1 / (2 * B) : ℝ) ≤ 1 := by
    have hgt : (1 / 2 : ℝ) < Real.exp (-(3 / 10 : ℝ)) := by
      have hexp_lt : Real.exp (3 / 10 : ℝ) < 2 := by
        have hb := Real.exp_bound (x := (3 / 10 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at hb
        have h1 := (abs_sub_le_iff.mp hb).1
        norm_num at h1 ⊢; linarith
      rw [Real.exp_neg]
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      norm_num at hexp_lt ⊢; linarith
    rw [div_le_one (by positivity)]; linarith
  let p : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * B))
  PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    have hp1 : p ≤ 1 := by
      simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hhalf
    exact add_tsub_cancel_of_le hp1)

lemma reciprocalTestPMF_true (B : ℝ) (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B) (hB1 : B ≤ 1) :
    (reciprocalTestPMF B hBlo hB1 true).toReal = 1 / (2 * B) := by
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  simp only [reciprocalTestPMF, PMF.ofFintype_apply, Bool.cond_true]
  exact ENNReal.toReal_ofReal (by positivity)

end ReciprocalTestLemma

end Papers.arxiv_2608_08616
