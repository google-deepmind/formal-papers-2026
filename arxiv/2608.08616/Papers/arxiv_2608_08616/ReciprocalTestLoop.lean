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

public import Papers.arxiv_2608_08616.ReciprocalTest
public import Papers.arxiv_2608_08616.UniformBits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Section 6.3.2: Execution of the Reciprocal Acceptance Test (Algorithm 6)

This module implements **Algorithm 6** (`ReciprocalTest`, `alg:samp-reciprocal-test`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`) as a program that only
accesses the procedure `𝒪 : CostedPMF Bool` by calling it, and derives **Lemma 6.5**
(`lem:samp-reciprocal-test`) from its execution:

1. **Local procedure `Coin()` (`coinLoop`)**: calls `𝒪` until it returns `1` (output `1`) or a
   fresh unbiased bit is `1` (output `0`). `coinLoop_invocations_eq` recovers the joint law of
   the output and the number of calls by unfolding this program.
2. **The walk on `(i, j)` (`walkStep`, `reciprocalTestCosted`)**: every iteration calls `Coin()`
   once or twice and updates the counters, with the early returns of the algorithm.
3. **Analysis**: the return-`0` probability from state `(i, j)` is
   `∑_k walkHitProb θ i k * j / (j + k)` and the expected number of counter changes is
   `(j / θ) * ∑_k walkHitProb θ i k * (1/j + ⋯ + 1/(j + k - 1))`. Both solve the one-iteration
   equations of the walk, so `Papers.arxiv_2608_08616.ReciprocalTest` evaluates them at the initial
   states, giving acceptance probability `1 / (2 B)` and at most `3 / B` expected calls to `𝒪`.

The probability `B = Pr[𝒪 = 0]` occurs only in the analysis, never in the program.
-/

public section

open Finset
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_08616

/-! ### 1. The Program -/

section Program

/-- One iteration of `Coin()`: call `𝒪`; return `1` if it returned `1`, and otherwise return `0`
if a fresh unbiased bit is `1`. -/
@[expose] noncomputable def coinStep (𝒪 : CostedPMF Bool) (_ : Unit) : CostedPMF (Bool ⊕ Unit) :=
  costBind 𝒪 fun o =>
    if o then costPure (Sum.inl true)
    else costBind fairBit fun b =>
      if b then costPure (Sum.inl false) else costPure (Sum.inr ())

/-- The local procedure `Coin()` of **Algorithm 6** (`alg:samp-reciprocal-test`). -/
@[expose] noncomputable def coinLoop (𝒪 : CostedPMF Bool) : CostedPMF Bool :=
  loopPMF true (coinStep 𝒪) ()

/-- With j = m + 1 the two counters fit in the word for 0 through 2j - 1. -/
@[expose] def walkWidth (m : ℕ) : ℕ := Nat.clog 2 (2 * (m + 1))

theorem walkWidth_fits {i m : ℕ} (hi : i < 2 * (m + 1)) :
    i < 2 ^ walkWidth m ∧ m + 1 < 2 ^ walkWidth m := by
  have h : 2 * (m + 1) ≤ 2 ^ walkWidth m := Nat.le_pow_clog (by decide) _
  omega

lemma walkWidth_le (m : ℕ) : walkWidth m ≤ m + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

/-- One iteration of the main loop of **Algorithm 6** (`alg:samp-reciprocal-test`) in state
`(i, j)`, stored as `(i, j - 1)` since `j ≥ 1` throughout. Each live iteration charges the binary
width of the counter word. An up-step draws unbiased bits until it obtains a uniform index in
`{1, …, j + 1}`, then charges one step to compare the result. -/
@[expose] noncomputable def walkStep (𝒪 : CostedPMF Bool) :
    ℕ × ℕ → CostedPMF (Bool ⊕ (ℕ × ℕ))
  | (0, _) => addCost 0 1 (costPure (Sum.inl false))
  | (i + 1, m) =>
    addCost 0 (walkWidth m) <| costBind (coinLoop 𝒪) fun c₁ =>
      if c₁ then
        costBind (coinLoop 𝒪) fun c₂ =>
          if c₂ then
            costBind (addCost 0 1 (drawFromBits (Fin (m + 2)))) fun d =>
              if d = 0 then costPure (Sum.inl true) else costPure (Sum.inr (i + 3, m + 1))
          else costPure (Sum.inr (i + 1, m))
      else costPure (Sum.inr (i, m))

/-- **Algorithm 6** (`ReciprocalTest`, Section 6.3.2, `alg:samp-reciprocal-test`): the reciprocal
Bernoulli factory. Its only access to `𝒪` is through calls, each of which charges the queries and
steps of that call. -/
@[expose] noncomputable def reciprocalTestCosted (𝒪 : CostedPMF Bool) : CostedPMF Bool :=
  costBind fairBit fun b₀ =>
    if b₀ then costPure true
    else costBind (coinLoop 𝒪) fun c =>
      if c then
        costBind fairBit fun b₁ =>
          if b₁ then costPure true else loopPMF true (walkStep 𝒪) (3, 1)
      else loopPMF true (walkStep 𝒪) (1, 0)

/-- A possible continuation of one live iteration, without forgetting which branches
have positive probability. -/
@[expose] def walkNext (𝒪 : CostedPMF Bool) (s t : ℕ × ℕ) : Prop :=
  ∃ z ∈ (walkStep 𝒪 s).support, z.val = Sum.inr t

private lemma bind_value {α β : Type*} {μ : CostedPMF α} {K : α → CostedPMF β}
    {z : CostedOutcome β} (h : z ∈ (costBind μ K).support) :
    ∃ x w, w ∈ (K x).support ∧ w.val = z.val := by
  obtain ⟨s, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact ⟨s.val, w, hw, rfl⟩

lemma walkNext_lt {𝒪 : CostedPMF Bool} {s t : ℕ × ℕ} (h : walkNext 𝒪 s t)
    (hi : s.1 < 2 * (s.2 + 1)) : t.1 < 2 * (t.2 + 1) := by
  obtain ⟨z, hz, hzv⟩ := h
  rcases s with ⟨_ | i, m⟩
  · simp only [walkStep, addCost, costPure, PMF.pure_map, PMF.mem_support_pure_iff] at hz
    subst z
    contradiction
  · rw [walkStep] at hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨b, w, hw, he⟩ := bind_value hy
    have hwv := he.trans hzv
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, costPure, PMF.mem_support_pure_iff] at hw
      subst w
      obtain rfl := Sum.inr.inj hwv
      dsimp only at hi ⊢
      omega
    | true =>
      simp only [↓reduceIte] at hw
      obtain ⟨d, v, hv, hve⟩ := bind_value hw
      have hvv := hve.trans hwv
      cases d with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, costPure, PMF.mem_support_pure_iff] at hv
        subst v
        obtain rfl := Sum.inr.inj hvv
        exact hi
      | true =>
        simp only [↓reduceIte] at hv
        obtain ⟨j, a, ha, hae⟩ := bind_value hv
        have hav := hae.trans hvv
        split at ha
        · simp only [costPure, PMF.mem_support_pure_iff] at ha
          subst a
          contradiction
        · simp only [costPure, PMF.mem_support_pure_iff] at ha
          subst a
          obtain rfl := Sum.inr.inj hav
          dsimp only at hi ⊢
          omega

/-- From either possible initial state, every visited state fits the charged word width. -/
theorem walkWidth_reachable {𝒪 : CostedPMF Bool} {s t : ℕ × ℕ}
    (hs : s = (1, 0) ∨ s = (3, 1)) (h : Relation.ReflTransGen (walkNext 𝒪) s t) :
    t.1 < 2 ^ walkWidth t.2 ∧ t.2 + 1 < 2 ^ walkWidth t.2 := by
  apply walkWidth_fits
  induction h with
  | refl => rcases hs with rfl | rfl <;> decide
  | tail _ h ih => exact walkNext_lt h ih

end Program

/-! ### 2. Analysis of `Coin()` -/

section CoinAnalysis

private lemma pmfProb_true_add_false (𝒪 : CostedPMF Bool) :
    pmfProb 𝒪 (fun z => z.val = true) = 1 - pmfProb 𝒪 (fun z => z.val = false) := by
  rw [← pmfProb_compl]
  exact pmfProb_congr 𝒪 fun z => by cases z.val <;> simp

private lemma inv_two_eq_ofReal : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma costExp_coinStep (a b : ℝ≥0∞) (𝒪 : CostedPMF Bool) (h : Bool ⊕ Unit → ℝ≥0∞) :
    costExp a b (coinStep 𝒪 ()) h = costExp a b 𝒪 (fun _ => 0) +
      (ENNReal.ofReal (1 - pmfProb 𝒪 (fun z => z.val = false)) * h (Sum.inl true) +
        ENNReal.ofReal (pmfProb 𝒪 (fun z => z.val = false)) *
          (b + 2⁻¹ * (h (Sum.inl false) + h (Sum.inr ())))) := by
  rw [coinStep, costExp_costBind, costExp_bool, pmfProb_true_add_false]
  simp only [↓reduceIte, Bool.false_eq_true, costExp_costPure, costExp_costBind, costExp_fairBit]

private lemma coinLoop_terminates (𝒪 : CostedPMF Bool) : LoopTerminates (coinStep 𝒪) () := by
  refine loopTerminates_of_rank (G := fun _ => 2) (fun _ => ?_) ENNReal.ofNat_ne_top
  rw [costExp_coinStep, costExp_zero_const]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add]
  rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, ← one_add_one_eq_two]
  exact add_le_add le_rfl (ENNReal.ofReal_le_one.mpr (pmfProb_le_one _ _))

private lemma coinLoop_prob_false {𝒪 : CostedPMF Bool} :
    pmfProb (coinLoop 𝒪) (fun z => z.val = false) =
      1 - coinProbOne (pmfProb 𝒪 (fun z => z.val = false)) := by
  set B := pmfProb 𝒪 (fun z => z.val = false) with hB_def
  have hB0 : 0 ≤ B := pmfProb_nonneg _ _
  have hB1 : B ≤ 1 := pmfProb_le_one _ _
  have h2B : 2 - B ≠ 0 := by linarith
  have hval : 1 - coinProbOne B = B / (2 - B) := by
    rw [coinProbOne]; field_simp; ring
  have hnn : 0 ≤ B / (2 - B) := div_nonneg hB0 (by linarith)
  have hfix := costExp_loopPMF_eq true (step := coinStep 𝒪)
    (g := fun x => if x = false then 1 else 0) (G := fun _ => ENNReal.ofReal (B / (2 - B)))
    (fun _ => by
      rw [costExp_coinStep, costExp_zero_const, ← hB_def]
      simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add]
      rw [inv_two_eq_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hnn,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hB0]
      congr 1
      field_simp; ring)
    ENNReal.ofReal_ne_top (fun _ => le_rfl) (coinLoop_terminates 𝒪)
  rw [pmfProb_eq_costExp (coinLoop 𝒪) (fun x => x = false), coinLoop, hfix,
    ENNReal.toReal_ofReal hnn, hval]

private lemma coinLoop_cost_le (a : ℝ≥0∞) {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    {𝒪 : CostedPMF Bool}
    (hcost : costExp a (ENNReal.ofReal b) 𝒪 (fun _ => 0) ≤ ENNReal.ofReal K) :
    let B := pmfProb 𝒪 (fun z => z.val = false)
    costExp a (ENNReal.ofReal b) (coinLoop 𝒪) (fun _ => 0) ≤
      ENNReal.ofReal ((K + b * B) * (2 / (2 - B))) := by
  intro B
  have hB0 : 0 ≤ B := pmfProb_nonneg _ _
  have hB1 : B ≤ 1 := pmfProb_le_one _ _
  have h2B : 0 < 2 - B := by linarith
  have hκ : 0 ≤ (K + b * B) * (2 / (2 - B)) := by positivity
  refine costExp_loopPMF_le a _ true
    (G := fun _ => ENNReal.ofReal ((K + b * B) * (2 / (2 - B)))) (fun _ => ?_)
    (coinLoop_terminates 𝒪)
  rw [costExp_coinStep]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add]
  refine (add_le_add hcost le_rfl).trans (le_of_eq ?_)
  rw [inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add hb (by positivity),
    ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_add hK (by positivity)]
  congr 1
  field_simp; ring

private lemma costExp_coinLoop_bind {α : Type*} (a b : ℝ≥0∞) (𝒪 : CostedPMF Bool)
    (K : Bool → CostedPMF α) (g : α → ℝ≥0∞) :
    let u := coinProbOne (pmfProb 𝒪 (fun z => z.val = false))
    costExp a b (costBind (coinLoop 𝒪) K) g = costExp a b (coinLoop 𝒪) (fun _ => 0) +
      (ENNReal.ofReal u * costExp a b (K true) g +
        ENNReal.ofReal (1 - u) * costExp a b (K false) g) := by
  intro u
  rw [costExp_costBind, costExp_bool, pmfProb_true_add_false, coinLoop_prob_false, sub_sub_cancel]

end CoinAnalysis

/-! ### 3. Analysis of the Walk -/

section WalkAnalysis

/-- Expectation of `f (number of increases)` under the first-passage law of the contracted walk
started at height `i`. -/
private noncomputable def walkSum (θ : ℝ) (i : ℕ) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (walkHitProb θ i k) * f k

private lemma walkSum_zero (θ : ℝ) (f : ℕ → ℝ≥0∞) : walkSum θ 0 f = f 0 := by
  rw [walkSum, tsum_eq_single 0]
  · have h : walkHitProb θ 0 0 = 1 := rfl
    rw [h, ENNReal.ofReal_one, one_mul]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h : walkHitProb θ 0 (m + 1) = 0 := by
      rw [walkHitProb, show 0 + 3 * (m + 1) = (3 * m + 2) + 1 by ring]; rfl
    rw [Nat.succ_eq_add_one, h, ENNReal.ofReal_zero, zero_mul]

private lemma walkSum_succ {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : ℕ) (f : ℕ → ℝ≥0∞) :
    walkSum θ (i + 1) f = ENNReal.ofReal (1 - θ) * walkSum θ i f +
      ENNReal.ofReal θ * walkSum θ (i + 3) fun k => f (k + 1) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have h0 : walkHitProb θ (i + 1) 0 = (1 - θ) * walkHitProb θ i 0 := rfl
  have hs : ∀ k, walkHitProb θ (i + 1) (k + 1) =
      (1 - θ) * walkHitProb θ i (k + 1) + θ * walkHitProb θ (i + 3) k := fun k => by
    simp only [walkHitProb]
    rw [show i + 1 + 3 * (k + 1) = (i + 3 * (k + 1)) + 1 by ring, walkHitProbStep,
      show i + 3 * (k + 1) = i + 3 + 3 * k by ring]
  rw [walkSum, walkSum, walkSum, tsum_eq_zero_add' CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun k => ENNReal.ofReal (walkHitProb θ i k) * f k)
      CompleteLattice.summable,
    mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, add_assoc, ← tsum_add, h0,
    ENNReal.ofReal_mul h1θ, mul_assoc]
  congr 1
  refine tsum_congr fun k => ?_
  rw [hs, ENNReal.ofReal_add (mul_nonneg h1θ (walkHitProb_nonneg hθ0 hθ1 _ _))
    (mul_nonneg hθ0 (walkHitProb_nonneg hθ0 hθ1 _ _)), ENNReal.ofReal_mul h1θ,
    ENNReal.ofReal_mul hθ0]
  ring

private lemma walkSum_mul_left (θ : ℝ) (i : ℕ) (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    walkSum θ i (fun k => c * f k) = c * walkSum θ i f := by
  rw [walkSum, walkSum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => by ring

private lemma walkSum_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 3) (i : ℕ) :
    walkSum θ i (fun _ => 1) = 1 := by
  have hθ1 : θ ≤ 1 := by linarith
  have h := tsum_walkHitProb_eq_pow hθ0 hθ1 zero_le_one le_rfl i
  have hs := summable_walkHitProb_mul_pow hθ0 hθ1 zero_le_one le_rfl i
  simp only [one_pow, mul_one, walkGF_one hθ0 hθ] at h hs
  rw [walkSum]
  simp only [mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => walkHitProb_nonneg hθ0 hθ1 i k) hs, h,
    ENNReal.ofReal_one]

private lemma walkSum_ofReal {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : Summable fun k => walkHitProb θ i k * f k) :
    walkSum θ i (fun k => ENNReal.ofReal (f k)) =
      ENNReal.ofReal (∑' k, walkHitProb θ i k * f k) := by
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (walkHitProb_nonneg hθ0 hθ1 i k) (hf k)) hs, walkSum]
  exact tsum_congr fun k => (ENNReal.ofReal_mul (walkHitProb_nonneg hθ0 hθ1 i k)).symm

private lemma costExp_walkStep_zero (a b : ℝ≥0∞) (𝒪 : CostedPMF Bool) (m : ℕ)
    (h : Bool ⊕ (ℕ × ℕ) → ℝ≥0∞) :
    costExp a b (walkStep 𝒪 (0, m)) h = b + h (Sum.inl false) := by
  rw [walkStep, costExp_addCost, costExp_costPure]
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]

private lemma costExp_uniform_draw (a b : ℝ≥0∞) (m : ℕ) (x y : ℝ≥0∞) :
    costExp a b (addCost 0 1 (drawFromBits (Fin (m + 2)))) (fun d => if d = 0 then x else y) =
      b + (b * indexBitCost (Fin (m + 2)) + (ENNReal.ofReal (1 / ((m : ℝ) + 2)) * x +
        ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * y)) := by
  have hcard : (((m + 2 : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / ((m : ℝ) + 2)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [costExp_addCost, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one,
    costExp_drawFromBits, tsum_fintype, Fin.sum_univ_succ]
  simp only [uniformPMF_apply, Fintype.card_fin, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 4
  push_cast; ring_nf

private lemma costExp_walkStep_succ (a b : ℝ≥0∞) (𝒪 : CostedPMF Bool) (i m : ℕ)
    (h : Bool ⊕ (ℕ × ℕ) → ℝ≥0∞) :
    let u := coinProbOne (pmfProb 𝒪 (fun z => z.val = false))
    let κ := costExp a b (coinLoop 𝒪) (fun _ => 0)
    costExp a b (walkStep 𝒪 (i + 1, m)) h =
      b * walkWidth m + (κ + (ENNReal.ofReal u * (κ + (ENNReal.ofReal u *
          (b + (b * indexBitCost (Fin (m + 2)) +
            (ENNReal.ofReal (1 / ((m : ℝ) + 2)) * h (Sum.inl true) +
            ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * h (Sum.inr (i + 3, m + 1))))) +
          ENNReal.ofReal (1 - u) * h (Sum.inr (i + 1, m)))) +
        ENNReal.ofReal (1 - u) * h (Sum.inr (i, m)))) := by
  intro u κ
  rw [walkStep, costExp_addCost, costExp_coinLoop_bind]
  simp only [↓reduceIte, Bool.false_eq_true, costExp_costPure, Nat.cast_zero, mul_zero, zero_add]
  rw [costExp_coinLoop_bind]
  simp only [↓reduceIte, Bool.false_eq_true, costExp_costPure, costExp_costBind]
  rw [← costExp_uniform_draw a b m (h (Sum.inl true)) (h (Sum.inr (i + 3, m + 1)))]
  congr 7
  refine costExp_congr _ _ _ fun d => ?_
  split_ifs <;> exact costExp_costPure _ _ _ _

private lemma ofReal_walk_combine {u F x y z : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hF : 0 ≤ F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal u * (ENNReal.ofReal u * (ENNReal.ofReal F * ENNReal.ofReal x) +
        ENNReal.ofReal (1 - u) * ENNReal.ofReal y) + ENNReal.ofReal (1 - u) * ENNReal.ofReal z =
      ENNReal.ofReal (u * (u * (F * x) + (1 - u) * y) + (1 - u) * z) := by
  have h1u : 0 ≤ 1 - u := by linarith
  rw [← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul h1u,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hu0,
    ← ENNReal.ofReal_mul h1u, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The walk drifts towards `i = 0`, so the main loop terminates almost surely. -/
private lemma walk_terminates {𝒪 : CostedPMF Bool}
    (hu : coinProbOne (pmfProb 𝒪 (fun z => z.val = false)) < 33 / 80) (s : ℕ × ℕ) :
    LoopTerminates (walkStep 𝒪) s := by
  refine loopTerminates_of_rank (G := fun s => ENNReal.ofReal (1 + 10 * (s.1 : ℝ)))
    (fun s => ?_) ENNReal.ofReal_ne_top
  set u := coinProbOne (pmfProb 𝒪 (fun z => z.val = false))
  have hu0 : 0 ≤ u := coinProbOne_nonneg (pmfProb_le_one _ _)
  rcases s with ⟨_ | i, m⟩
  · rw [costExp_walkStep_zero]
    simp only [Sum.elim_inl, add_zero, Nat.cast_zero, mul_zero, ENNReal.ofReal_one, le_refl]
  · rw [costExp_walkStep_succ, costExp_zero_const]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, zero_add]
    have hF0 : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have hF1 : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    set F := ((m : ℝ) + 1) / ((m : ℝ) + 2)
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [ofReal_walk_combine hu0 (by linarith) hF0 (by positivity) (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
        have h1u : 0 ≤ 1 - u := by linarith
        positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have hx : F * (1 + 10 * ((i : ℝ) + 3)) ≤ 1 + 10 * ((i : ℝ) + 3) :=
      mul_le_of_le_one_left (by positivity) hF1
    have h2 := mul_le_mul_of_nonneg_left hx (mul_nonneg hu0 hu0)
    nlinarith

/-- Return-`0` probability of the main loop from state `(i, m + 1)`. -/
private noncomputable def walkZero (θ : ℝ) (s : ℕ × ℕ) : ℝ≥0∞ :=
  walkSum θ s.1 fun k => ENNReal.ofReal (((s.2 : ℝ) + 1) / ((s.2 : ℝ) + 1 + k))

private lemma walkZero_zero (θ : ℝ) (m : ℕ) : walkZero θ (0, m) = 1 := by
  rw [walkZero, walkSum_zero, Nat.cast_zero, add_zero, div_self (by positivity),
    ENNReal.ofReal_one]

private lemma walkZero_succ {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i m : ℕ) :
    walkZero θ (i + 1, m) = ENNReal.ofReal (1 - θ) * walkZero θ (i, m) +
      ENNReal.ofReal θ *
        (ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * walkZero θ (i + 3, m + 1)) := by
  rw [walkZero, walkSum_succ hθ0 hθ1, walkZero, walkZero]
  congr 2
  rw [← walkSum_mul_left, walkSum, walkSum]
  refine tsum_congr fun k => ?_
  have hF : (0 : ℝ) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
  rw [← ENNReal.ofReal_mul hF]
  congr 2
  push_cast
  have h1 : (m : ℝ) + 1 + (k + 1) ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 + 1 + k ≠ 0 := by positivity
  have h3 : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [div_mul_div_comm, div_eq_div_iff h1 (mul_ne_zero h3 h2)]
  ring

private lemma walkZero_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 3) (s : ℕ × ℕ) :
    walkZero θ s ≤ 1 := by
  have h : ∀ k : ℕ, ENNReal.ofReal (walkHitProb θ s.1 k) *
      ENNReal.ofReal (((s.2 : ℝ) + 1) / ((s.2 : ℝ) + 1 + k)) ≤
      ENNReal.ofReal (walkHitProb θ s.1 k) * 1 := fun k => by
    refine mul_le_mul_right (ENNReal.ofReal_le_one.mpr ?_) _
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hle : walkZero θ s ≤ walkSum θ s.1 fun _ => 1 := tsum_le_tsum h
  exact hle.trans_eq (walkSum_one hθ0 hθ s.1)

private lemma contractedTheta_mul (u : ℝ) :
    (1 - u + u ^ 2) * contractedTheta u = u ^ 2 ∧
      (1 - u + u ^ 2) * (1 - contractedTheta u) = 1 - u := by
  have hd : 0 < 1 - u + u ^ 2 := by nlinarith
  rw [contractedTheta]
  constructor <;> field_simp
  ring

/-- Output law of the main loop: it returns `0` from `(i, m + 1)` with probability
`∑_k walkHitProb θ i k * (m + 1) / (m + 1 + k)`. -/
private lemma walk_return_zero {𝒪 : CostedPMF Bool}
    (hu : coinProbOne (pmfProb 𝒪 (fun z => z.val = false)) < 33 / 80) (s : ℕ × ℕ) :
    costExp 0 0 (loopPMF true (walkStep 𝒪) s) (fun x => if x = false then 1 else 0) =
      walkZero (contractedTheta (coinProbOne (pmfProb 𝒪 (fun z => z.val = false)))) s := by
  set u := coinProbOne (pmfProb 𝒪 (fun z => z.val = false)) with hu_def
  have hu0 : 0 ≤ u := coinProbOne_nonneg (pmfProb_le_one _ _)
  have h1u : 0 ≤ 1 - u := by linarith
  set θ := contractedTheta u
  have hθ0 : 0 ≤ θ := contractedTheta_nonneg hu0 (by linarith)
  have hθ : θ < 1 / 3 := (contractedTheta_lt_9_div_40 hu0 hu).trans (by norm_num)
  have hθ1 : θ ≤ 1 := by linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  obtain ⟨hd1, hd2⟩ := contractedTheta_mul u
  refine costExp_loopPMF_eq true (fun s => ?_) ENNReal.one_ne_top (walkZero_le_one hθ0 hθ)
    (walk_terminates hu s)
  rcases s with ⟨_ | i, m⟩
  · rw [costExp_walkStep_zero, walkZero_zero]
    simp only [Sum.elim_inl, ↓reduceIte, zero_add]
  · rw [costExp_walkStep_succ, costExp_zero_const, ← hu_def]
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul,
      zero_add]
    rw [walkZero_succ hθ0 hθ1 i m]
    set X := walkZero θ (i, m)
    set Y := ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * walkZero θ (i + 3, m + 1)
    have f1 : ENNReal.ofReal u * ENNReal.ofReal u +
        ENNReal.ofReal u * ENNReal.ofReal (1 - u) * ENNReal.ofReal θ = ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul hu0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      linear_combination -hd1
    have f2 : ENNReal.ofReal u * ENNReal.ofReal (1 - u) * ENNReal.ofReal (1 - θ) +
        ENNReal.ofReal (1 - u) = ENNReal.ofReal (1 - θ) := by
      rw [← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) h1u]
      congr 1
      linear_combination -hd2
    calc _ = (ENNReal.ofReal u * ENNReal.ofReal (1 - u) * ENNReal.ofReal (1 - θ) +
            ENNReal.ofReal (1 - u)) * X +
          (ENNReal.ofReal u * ENNReal.ofReal u +
            ENNReal.ofReal u * ENNReal.ofReal (1 - u) * ENNReal.ofReal θ) * Y := by ring
      _ = _ := by rw [f1, f2]

/-- An up-step increases the range from j to j+1 but continues with probability j/(j+1).
The drift of (11/2) i j covers j digits of counter work per iteration and 2j expected
bits per up-step, including the retries of the uniform draw. -/
private noncomputable def bitPotential (s : ℕ × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (11 / 2 * (s.1 : ℝ) * (s.2 + 1 : ℝ))

private lemma walkBits_le (m : ℕ) :
    indexBitCost (Fin (m + 2)) ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1)) := by
  have h : Nat.clog 2 (m + 2) ≤ m + 1 := by
    have hm : m + 2 ≤ 2 ^ (m + 1) := by
      induction m with
      | zero => decide
      | succ n ih => rw [pow_succ _ (n + 1)]; omega
    exact Nat.clog_le_of_le_pow hm
  refine (indexBitCost_le _).trans ?_
  rw [Fintype.card_fin, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl (by exact_mod_cast h)

private lemma bitPotential_step {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 33 / 80) (i m : ℕ) :
    let F := ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2))
    (walkWidth m : ℝ≥0∞) + ENNReal.ofReal (u ^ 2) * indexBitCost (Fin (m + 2)) +
      (ENNReal.ofReal (1 - u) * bitPotential (i, m) +
        ENNReal.ofReal (u ^ 2) * (F * bitPotential (i + 3, m + 1)) +
        ENNReal.ofReal u * ENNReal.ofReal (1 - u) * bitPotential (i + 1, m)) ≤
      bitPotential (i + 1, m) := by
  intro F
  have hw : (walkWidth m : ℝ≥0∞) ≤ ENNReal.ofReal ((m : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    exact_mod_cast walkWidth_le m
  refine le_trans (add_le_add (add_le_add hw (mul_le_mul' le_rfl (walkBits_le m))) le_rfl) ?_
  have h1u : 0 ≤ 1 - u := by linarith
  have hineq : 1 + 2 * u ^ 2 ≤ 11 / 2 * (1 - u - 2 * u ^ 2) := by nlinarith
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  simp only [bitPotential, F]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add hm (by positivity),
    ← ENNReal.ofReal_mul h1u,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have he : ((m : ℝ) + 1) / ((m : ℝ) + 2) * (11 / 2 * ((i : ℝ) + 3) * (m + 1 + 1 : ℝ)) =
      11 / 2 * ((i : ℝ) + 3) * ((m : ℝ) + 1) := by
    rw [add_assoc (m : ℝ), one_add_one_eq_two]
    field_simp
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hineq hm]

/-- Expected cost of the main loop: a solution `S` of the one-change recurrence of the contracted
walk bounds the expected number of counter changes, each of which costs `(κ + u κ + u² b) / d`
with `d = 1 - u + u²` after accounting for iterations that leave `(i, j)` unchanged.
The additional potential pays the counter widths and the exact uniform draw in unbiased bits. -/
private lemma walk_cost_le (a b : ℝ≥0∞) {𝒪 : CostedPMF Bool}
    (hu : coinProbOne (pmfProb 𝒪 (fun z => z.val = false)) < 33 / 80) {S : ℕ × ℕ → ℝ≥0∞} :
    let u := coinProbOne (pmfProb 𝒪 (fun z => z.val = false))
    let θ := contractedTheta u
    let κ := costExp a b (coinLoop 𝒪) (fun _ => 0)
    (∀ i m : ℕ, 1 + (ENNReal.ofReal (1 - θ) * S (i, m) + ENNReal.ofReal θ *
        (ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * S (i + 3, m + 1))) ≤ S (i + 1, m)) →
    ∀ s, costExp a b (loopPMF true (walkStep 𝒪) s) (fun _ => 0) ≤
      b + (κ + ENNReal.ofReal u * κ + ENNReal.ofReal (u ^ 2) * b) *
        ENNReal.ofReal (1 / (1 - u + u ^ 2)) * S s + b * bitPotential s := by
  intro u θ κ hS s
  have hu0 : 0 ≤ u := coinProbOne_nonneg (pmfProb_le_one _ _)
  have h1u : 0 ≤ 1 - u := by linarith
  have hd : 0 < 1 - u + u ^ 2 := by nlinarith
  have hθ0 : 0 ≤ θ := contractedTheta_nonneg hu0 (by linarith)
  have h1θ : 0 ≤ 1 - θ := by linarith [contractedTheta_lt_9_div_40 hu0 hu]
  obtain ⟨hd1, hd2⟩ := contractedTheta_mul u
  set e := κ + ENNReal.ofReal u * κ + ENNReal.ofReal (u ^ 2) * b
  refine costExp_loopPMF_le a b true
    (G := fun s => b + e * ENNReal.ofReal (1 / (1 - u + u ^ 2)) * S s + b * bitPotential s)
    (fun s => ?_) (walk_terminates hu s)
  rcases s with ⟨_ | i, m⟩
  · rw [costExp_walkStep_zero, Sum.elim_inl]
    exact le_trans (add_le_add le_rfl zero_le) le_self_add
  · rw [costExp_walkStep_succ]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add]
    set c := e * ENNReal.ofReal (1 / (1 - u + u ^ 2)) with hc_def
    set F := ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2))
    set Dd := ENNReal.ofReal (1 - u + u ^ 2)
    have hF1 : F ≤ 1 := by
      refine ENNReal.ofReal_le_one.mpr ?_
      rw [div_le_one (by positivity)]; linarith
    have hcd : c * Dd = e := by
      rw [hc_def, mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hd.ne',
        ENNReal.ofReal_one, mul_one]
    have hDV : Dd * ENNReal.ofReal (1 - θ) = ENNReal.ofReal (1 - u) := by
      rw [← ENNReal.ofReal_mul hd.le, hd2]
    have hDU : Dd * ENNReal.ofReal θ = ENNReal.ofReal (u ^ 2) := by
      rw [← ENNReal.ofReal_mul hd.le, hd1]
    have hUU : ENNReal.ofReal u * ENNReal.ofReal u = ENNReal.ofReal (u ^ 2) := by
      rw [← ENNReal.ofReal_mul hu0, sq]
    have hone : Dd + ENNReal.ofReal u * ENNReal.ofReal (1 - u) = 1 := by
      rw [← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_add hd.le (by positivity),
        ← ENNReal.ofReal_one]
      congr 1; ring
    have hprob : ENNReal.ofReal (u ^ 2) * F + ENNReal.ofReal u * ENNReal.ofReal (1 - u) +
        ENNReal.ofReal (1 - u) ≤ 1 := by
      refine (add_le_add (add_le_add (mul_le_of_le_one_right zero_le hF1) le_rfl) le_rfl).trans
        (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) h1u, ← ENNReal.ofReal_one]
      congr 1; ring
    have hkey : e + c * (ENNReal.ofReal (1 - u) * S (i, m) +
          ENNReal.ofReal (u ^ 2) * (F * S (i + 3, m + 1)) +
          ENNReal.ofReal u * ENNReal.ofReal (1 - u) * S (i + 1, m)) ≤ c * S (i + 1, m) := by
      calc _ = c * Dd * (1 + (ENNReal.ofReal (1 - θ) * S (i, m) +
              ENNReal.ofReal θ * (F * S (i + 3, m + 1)))) +
            c * (ENNReal.ofReal u * ENNReal.ofReal (1 - u)) * S (i + 1, m) := by
            rw [← hDV, ← hDU, ← hcd]; ring
        _ ≤ c * Dd * S (i + 1, m) +
            c * (ENNReal.ofReal u * ENNReal.ofReal (1 - u)) * S (i + 1, m) :=
            add_le_add (mul_le_mul_right (hS i m) _) le_rfl
        _ = c * (Dd + ENNReal.ofReal u * ENNReal.ofReal (1 - u)) * S (i + 1, m) := by ring
        _ = c * S (i + 1, m) := by rw [hone, mul_one]
    calc _ = (ENNReal.ofReal (u ^ 2) * F + ENNReal.ofReal u * ENNReal.ofReal (1 - u) +
            ENNReal.ofReal (1 - u)) * b +
          (e + c * (ENNReal.ofReal (1 - u) * S (i, m) +
            ENNReal.ofReal (u ^ 2) * (F * S (i + 3, m + 1)) +
            ENNReal.ofReal u * ENNReal.ofReal (1 - u) * S (i + 1, m))) +
          b * (walkWidth m + ENNReal.ofReal (u ^ 2) * indexBitCost (Fin (m + 2)) +
            (ENNReal.ofReal (1 - u) * bitPotential (i, m) +
              ENNReal.ofReal (u ^ 2) * (F * bitPotential (i + 3, m + 1)) +
              ENNReal.ofReal u * ENNReal.ofReal (1 - u) * bitPotential (i + 1, m))) := by
          rw [← hUU]; simp only [e, ← hUU]; ring
      _ ≤ 1 * b + c * S (i + 1, m) + b * bitPotential (i + 1, m) :=
        add_le_add (add_le_add (mul_le_mul_left hprob _) hkey)
          (mul_le_mul' le_rfl (bitPotential_step hu0 hu i m))
      _ = b + c * S (i + 1, m) + b * bitPotential (i + 1, m) := by rw [one_mul]

/-! #### Expected number of counter changes from the two initial states -/

/-- Partial harmonic sum `1/(m+1) + ⋯ + 1/(m+k)`. -/
private noncomputable def harmonicFrom (m k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range k, 1 / ((m : ℝ) + 1 + l)

private lemma harmonicFrom_nonneg (m k : ℕ) : 0 ≤ harmonicFrom m k :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma harmonicFrom_succ (m k : ℕ) :
    harmonicFrom m (k + 1) = 1 / ((m : ℝ) + 1) + harmonicFrom (m + 1) k := by
  rw [harmonicFrom, Finset.sum_range_succ', Nat.cast_zero, add_zero, add_comm, harmonicFrom]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring

/-- Expected number of counter changes of the contracted walk from `(i, m + 1)`. -/
private noncomputable def walkChanges (θ : ℝ) (s : ℕ × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((s.2 : ℝ) + 1) / θ) *
    walkSum θ s.1 fun k => ENNReal.ofReal (harmonicFrom s.2 k)

private lemma walkChanges_succ {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1 / 3) (i m : ℕ) :
    1 + (ENNReal.ofReal (1 - θ) * walkChanges θ (i, m) + ENNReal.ofReal θ *
        (ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * walkChanges θ (i + 3, m + 1))) =
      walkChanges θ (i + 1, m) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsplit : walkSum θ (i + 3) (fun k => ENNReal.ofReal (harmonicFrom m (k + 1))) =
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
        walkSum θ (i + 3) fun k => ENNReal.ofReal (harmonicFrom (m + 1) k) := by
    conv_rhs => rw [← mul_one (ENNReal.ofReal (1 / ((m : ℝ) + 1))),
      ← walkSum_one hθ0.le hθ (i + 3), ← walkSum_mul_left]
    rw [walkSum, walkSum, walkSum, ← tsum_add]
    refine tsum_congr fun k => ?_
    rw [harmonicFrom_succ, ENNReal.ofReal_add (by positivity) (harmonicFrom_nonneg _ _)]
    ring
  rw [walkChanges, walkChanges, walkChanges, walkSum_succ hθ0.le (by linarith) i, hsplit]
  have h1 : ENNReal.ofReal (((m : ℝ) + 1) / θ) *
      (ENNReal.ofReal θ * ENNReal.ofReal (1 / ((m : ℝ) + 1))) = 1 := by
    rw [← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  have h2 : ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
      ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) / θ) = ENNReal.ofReal (((m : ℝ) + 1) / θ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  set X := walkSum θ i fun k => ENNReal.ofReal (harmonicFrom m k)
  set Y := walkSum θ (i + 3) fun k => ENNReal.ofReal (harmonicFrom (m + 1) k)
  calc _ = 1 + (ENNReal.ofReal (1 - θ) * (ENNReal.ofReal (((m : ℝ) + 1) / θ) * X) +
        ENNReal.ofReal θ * ((ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
          ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) + 1) / θ)) * Y)) := by ring
    _ = ENNReal.ofReal (((m : ℝ) + 1) / θ) *
          (ENNReal.ofReal θ * ENNReal.ofReal (1 / ((m : ℝ) + 1))) +
        (ENNReal.ofReal (1 - θ) * (ENNReal.ofReal (((m : ℝ) + 1) / θ) * X) +
          ENNReal.ofReal θ * (ENNReal.ofReal (((m : ℝ) + 1) / θ) * Y)) := by rw [h1, h2]
    _ = _ := by ring

/-- The expected number `1 + θ M` of counter changes from the initial state `(1, 1)` is at most
`1 + (74/25) θ`. -/
private lemma walkChanges_one_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 9 / 40) :
    walkChanges θ (1, 0) ≤ ENNReal.ofReal (1 + θ * (74 / 25)) := by
  have hθ13 : θ < 1 / 3 := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hsumm := summable_walkHitProb_mul_harmonicReal hθ0 hθ13
  have hfun : (fun k => ENNReal.ofReal (harmonicFrom 0 k)) =
      fun k => ENNReal.ofReal (harmonicReal k) := by
    funext k
    congr 1
    rw [harmonicFrom, harmonicReal_def]
    exact Finset.sum_congr rfl fun l _ => by push_cast; ring
  rw [walkChanges, hfun, walkSum_ofReal hθ0.le hθ1 1 harmonicReal_nonneg hsumm,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_zero, zero_add]
  exact (harmonic_walkHitProb_bound hθ0 hθ).le

/-- The expected number of counter changes from the initial state `(3, 2)` is at most
`2 * (74/25)`. -/
private lemma walkChanges_three_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 9 / 40) :
    walkChanges θ (3, 1) ≤ ENNReal.ofReal (2 * (74 / 25)) := by
  have hrec := walkChanges_succ hθ0 (by linarith : θ < 1 / 3) 0 0
  have hzero : walkChanges θ (0, 0) = 0 := by
    rw [walkChanges, walkSum_zero, harmonicFrom, Finset.sum_range_zero, ENNReal.ofReal_zero,
      mul_zero]
  have hle := hrec.le.trans (walkChanges_one_le hθ0 hθ)
  rw [hzero, mul_zero, zero_add, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.add_le_add_iff_left ENNReal.one_ne_top, ENNReal.ofReal_mul hθ0.le,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hθ0).ne' ENNReal.ofReal_ne_top] at hle
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2)) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    congr 1
    norm_num
  calc walkChanges θ (3, 1)
      = 2 * (ENNReal.ofReal (((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2)) * walkChanges θ (3, 1)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 * ENNReal.ofReal (74 / 25) := mul_le_mul_right hle _
    _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]

end WalkAnalysis

/-! ### 4. Lemma 6.5 (`lem:samp-reciprocal-test`) -/

section ReciprocalTestSpec

/-- **Lemma 6.5** (`lem:samp-reciprocal-test`): acceptance probability and expected query/step
bounds of the execution `reciprocalTestCosted 𝒪` of **Algorithm 6**. -/
structure ReciprocalTestCostedSpec (𝒪 : CostedPMF Bool) : Prop where
  /-- Exact acceptance probability `1 / (2 * B)` where `B = Pr[𝒪 = false]`. -/
  acceptProb :
    pmfProb (reciprocalTestCosted 𝒪) (fun z => z.val = true) =
      1 / (2 * pmfProb 𝒪 (fun z => z.val = false))
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (reciprocalTestCosted 𝒪)
  /-- Expected oracle queries bounded by `(3 / B) * E[queries(𝒪)]`. -/
  expQueries_le :
    pmfExpQueries (reciprocalTestCosted 𝒪) ≤
      (3 / pmfProb 𝒪 (fun z => z.val = false)) * pmfExpQueries 𝒪
  /-- Expected time steps bounded by `(3 / B) * E[steps(𝒪)] + 10`. -/
  expSteps_le :
    pmfExpSteps (reciprocalTestCosted 𝒪) ≤
      (3 / pmfProb 𝒪 (fun z => z.val = false)) * pmfExpSteps 𝒪 + 10

private lemma costExp_reciprocalTest (a b : ℝ≥0∞) (𝒪 : CostedPMF Bool) (g : Bool → ℝ≥0∞) :
    let u := coinProbOne (pmfProb 𝒪 (fun z => z.val = false))
    costExp a b (reciprocalTestCosted 𝒪) g =
      b + 2⁻¹ * (g true + (costExp a b (coinLoop 𝒪) (fun _ => 0) +
        (ENNReal.ofReal u *
            (b + 2⁻¹ * (g true + costExp a b (loopPMF true (walkStep 𝒪) (3, 1)) g)) +
          ENNReal.ofReal (1 - u) * costExp a b (loopPMF true (walkStep 𝒪) (1, 0)) g))) := by
  intro u
  rw [reciprocalTestCosted, costExp_costBind, costExp_fairBit]
  simp only [↓reduceIte, Bool.false_eq_true, costExp_costPure]
  rw [costExp_coinLoop_bind]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [costExp_costBind a b fairBit, costExp_fairBit]
  simp only [↓reduceIte, Bool.false_eq_true, costExp_costPure]
  rfl

private lemma walkZero_initial {B : ℝ} (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B) (hB1 : B ≤ 1) :
    let u := coinProbOne B
    let θ := contractedTheta u
    2⁻¹ * (ENNReal.ofReal u * (2⁻¹ * walkZero θ (3, 1)) +
      ENNReal.ofReal (1 - u) * walkZero θ (1, 0)) = ENNReal.ofReal (reciprocalTestProbZero B) := by
  intro u θ
  by_cases hBeq : B = 1
  · have hu : u = 0 := by simp only [u, coinProbOne, hBeq, sub_self, mul_zero, zero_div]
    have hθ : θ = 0 := by simp only [θ, hu, contractedTheta]; norm_num
    have h1 : walkZero 0 (1, 0) = 1 := by
      rw [walkZero_succ le_rfl zero_le_one, walkZero_zero, ENNReal.ofReal_zero, zero_mul,
        add_zero, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [hu, hθ, h1, ENNReal.ofReal_zero, zero_mul, zero_add, sub_zero, ENNReal.ofReal_one, mul_one,
      mul_one, reciprocalTestProbZero, ite_eq_left hBeq, inv_two_eq_ofReal]
  have hu0 : 0 < u := div_pos (by linarith [lt_of_le_of_ne hB1 hBeq]) (by linarith)
  have hu_lt : u < 33 / 80 := coinProbOne_lt_33_div_80 hBlo hB1
  have hθ0 : 0 < θ := div_pos (pow_pos hu0 2) (by nlinarith)
  have hθ1 : θ ≤ 1 := by linarith [contractedTheta_lt_9_div_40 hu0.le hu_lt]
  have hsum : ∀ (i m : ℕ), Summable fun k : ℕ =>
      walkHitProb θ i k * (((m : ℝ) + 1) / ((m : ℝ) + 1 + k)) := fun i m => by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (walkHitProb_nonneg hθ0.le hθ1 i k) (by positivity)) (fun k => ?_)
      (summable_walkHitProb_mul_pow hθ0.le hθ1 zero_le_one le_rfl i)
    refine mul_le_mul_of_nonneg_left ?_ (walkHitProb_nonneg hθ0.le hθ1 i k)
    rw [one_pow, div_le_one (by positivity)]
    exact le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hval : ∀ i m : ℕ, walkZero θ (i, m) =
      ENNReal.ofReal (((m : ℝ) + 1) * ∑' k : ℕ, walkHitProb θ i k / ((k : ℝ) + (m + 1))) :=
    fun i m => by
      rw [walkZero, walkSum_ofReal hθ0.le hθ1 i (fun k => by positivity) (hsum i m),
        ← tsum_mul_left]
      congr 1
      exact tsum_congr fun k => by ring
  have hnn : ∀ i m : ℕ, 0 ≤ ∑' k : ℕ, walkHitProb θ i k / ((k : ℝ) + (m + 1)) := fun i m =>
    tsum_nonneg fun k => div_nonneg (walkHitProb_nonneg hθ0.le hθ1 i k) (by positivity)
  have h1 := hnn 1 0
  have h3 := hnn 3 1
  have h1u : 0 ≤ 1 - u := by linarith
  rw [hval, hval, inv_two_eq_ofReal, reciprocalTestProbZero, ite_eq_right hBeq]
  push_cast at h1 h3 ⊢
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hu0.le, ← ENNReal.ofReal_mul h1u,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num
  ring

private lemma reciprocalTest_acceptProb {𝒪 : CostedPMF Bool}
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ pmfProb 𝒪 (fun z => z.val = false)) :
    pmfProb (reciprocalTestCosted 𝒪) (fun z => z.val = true) =
      1 / (2 * pmfProb 𝒪 (fun z => z.val = false)) := by
  set B := pmfProb 𝒪 (fun z => z.val = false) with hB_def
  have hB1 : B ≤ 1 := pmfProb_le_one _ _
  have hu : coinProbOne B < 33 / 80 := coinProbOne_lt_33_div_80 hBlo hB1
  have hzero : 0 ≤ reciprocalTestProbZero B := by
    have h := reciprocalTestProbOne_eq hBlo hB1
    have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
    have hle := inv_two_mul_le_one_of_exp_le hBlo
    rw [reciprocalTestProbOne] at h
    linarith
  rw [pmfProb_true_add_false, pmfProb_eq_costExp (reciprocalTestCosted 𝒪) (fun x => x = false),
    costExp_reciprocalTest, walk_return_zero hu, walk_return_zero hu, ← hB_def,
    costExp_zero_const]
  simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
  rw [walkZero_initial hBlo hB1, ENNReal.toReal_ofReal hzero]
  exact reciprocalTestProbOne_eq hBlo hB1

/-- Solution of the counter-change recurrence used in the cost bound. For `B = 1` the walk is
deterministic and makes exactly `i` changes. -/
private lemma exists_walkChanges {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 33 / 80) :
    let θ := contractedTheta u
    ∃ S : ℕ × ℕ → ℝ≥0∞,
      (∀ i m : ℕ, 1 + (ENNReal.ofReal (1 - θ) * S (i, m) + ENNReal.ofReal θ *
        (ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2)) * S (i + 3, m + 1))) ≤ S (i + 1, m)) ∧
      S (1, 0) ≤ ENNReal.ofReal (1 + θ * (74 / 25)) ∧
      S (3, 1) ≤ ENNReal.ofReal (2 * (74 / 25)) := by
  intro θ
  rcases hu0.eq_or_lt with h0 | hu_pos
  · have hθ : θ = 0 := by simp only [θ, ← h0, contractedTheta]; norm_num
    refine ⟨fun s => s.1, fun i m => ?_, ?_, ?_⟩
    · rw [hθ, sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero, zero_mul, add_zero, one_mul]
      push_cast
      rw [add_comm]
    · rw [hθ, zero_mul, add_zero, ENNReal.ofReal_one]
      exact Nat.cast_one.le
    · exact (ENNReal.ofReal_natCast 3).symm.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  · have hθ0 : 0 < θ := div_pos (pow_pos hu_pos 2) (by nlinarith)
    have hθ_lt : θ < 9 / 40 := contractedTheta_lt_9_div_40 hu0 hu
    exact ⟨walkChanges θ, fun i m => (walkChanges_succ hθ0 (by linarith) i m).le,
      walkChanges_one_le hθ0 hθ_lt, walkChanges_three_le hθ0 hθ_lt⟩

/-- Numerical evaluation of the total expected cost of `ReciprocalTest`. -/
private lemma reciprocalTest_total_le {B K b : ℝ} (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B)
    (hB1 : B ≤ 1) (hK : 0 ≤ K) (hb : 0 ≤ b) :
    let u := coinProbOne B
    let k := (K + b * B) * (2 / (2 - B))
    let c := (k + u * k + u ^ 2 * b) * (1 / (1 - u + u ^ 2))
    b + 1 / 2 * (k + (u * (b + 1 / 2 * (b + c * (2 * (74 / 25)) + b * 33)) +
      (1 - u) * (b + c * (1 + contractedTheta u * (74 / 25)) + b * (11 / 2)))) ≤
          3 / B * K + 10 * b := by
  intro u k c
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have h2B : 0 < 2 - B := by linarith
  have hu0 : 0 ≤ u := coinProbOne_nonneg hB1
  have hu : u < 33 / 80 := coinProbOne_lt_33_div_80 hBlo hB1
  have hd : 0 < 1 - u + u ^ 2 := by nlinarith
  set d := 1 - u + u ^ 2 with hd_def
  set A := 1 - u + u / d * (74 / 25) with hA_def
  have hA0 : 0 ≤ A := by
    have : 0 ≤ u / d * (74 / 25) := by positivity
    linarith
  -- expected number of changes before termination, weighted over the two initial states
  have hsumA : u * (74 / 25) + (1 - u) * (1 + contractedTheta u * (74 / 25)) = A := by
    rw [hA_def, contractedTheta, ← hd_def]
    field_simp
    rw [hd_def]
    ring
  have hr : 1 / 2 * (2 / (2 - B)) = (1 - u) / B := by
    have h1u : 1 - u = B / (2 - B) := by
      simp only [u, coinProbOne]; field_simp; ring
    rw [h1u]
    field_simp
  have hcalls : (1 - u) / B * (1 + (1 + u) / d * A) ≤ 3 / B := by
    have hnum : 1 - u + (1 - u ^ 2) / d * A ≤ 3 := by
      rcases hu0.eq_or_lt with h0 | hu_pos
      · simp only [hA_def, hd_def, ← h0]; norm_num
      · exact (reciprocalTest_calls_num_lt_three hu_pos hu).le
    calc (1 - u) / B * (1 + (1 + u) / d * A) = (1 - u + (1 - u ^ 2) / d * A) / B := by
          field_simp; ring
      _ ≤ 3 / B := div_le_div_of_nonneg_right hnum hBpos.le
  have hwalk : u ^ 2 / d * A ≤ 206 / 400 := by
    have h1 : (1 - u) * (1 + (1 + u) / d * A) ≤ 3 := by
      have := mul_le_mul_of_nonneg_right hcalls hBpos.le
      rwa [div_mul_cancel₀ _ hBpos.ne', div_mul_eq_mul_div, div_mul_cancel₀ _ hBpos.ne'] at this
    have h2 : 0 ≤ (1 + u) / d * A := by positivity
    have h3 : (1 + u) / d * A ≤ 206 / 50 := by nlinarith
    have h4 : 8 * u ^ 2 ≤ 1 + u := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 hd.le) hA0
    rw [show (206 : ℝ) / 400 = (206 / 50) / 8 by norm_num, le_div_iff₀' (by norm_num),
      ← mul_assoc, ← mul_div_assoc]
    exact h5.trans h3
  have hkcalls : 1 / 2 * k * (1 + (1 + u) / d * A) ≤ 3 / B * K + 3 * b := by
    have hk : 1 / 2 * k = (K + b * B) * ((1 - u) / B) := by rw [← hr]; ring
    rw [hk, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hcalls (by positivity)).trans_eq ?_
    field_simp
  have hsplit : b + 1 / 2 * (k + (u * (b + 1 / 2 * (b + c * (2 * (74 / 25)) + b * 33)) +
      (1 - u) * (b + c * (1 + contractedTheta u * (74 / 25)) + b * (11 / 2)))) =
      1 / 2 * k * (1 + (1 + u) / d * A) +
        b * (1 + 1 / 2 * (1 + u / 2 + u ^ 2 / d * A) + 11 / 4 * (1 + 2 * u)) := by
    rw [← hsumA]
    simp only [c]
    ring
  rw [hsplit]
  have hb2 : b * (1 + 1 / 2 * (1 + u / 2 + u ^ 2 / d * A) + 11 / 4 * (1 + 2 * u)) ≤ b * 7 :=
    mul_le_mul_of_nonneg_left (by linarith) hb
  linarith

private lemma reciprocalTest_cost_le (a : ℝ≥0∞) {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    {𝒪 : CostedPMF Bool}
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ pmfProb 𝒪 (fun z => z.val = false))
    (hcost : costExp a (ENNReal.ofReal b) 𝒪 (fun _ => 0) ≤ ENNReal.ofReal K) :
    costExp a (ENNReal.ofReal b) (reciprocalTestCosted 𝒪) (fun _ => 0) ≤
      ENNReal.ofReal (3 / pmfProb 𝒪 (fun z => z.val = false) * K + 10 * b) := by
  set B := pmfProb 𝒪 (fun z => z.val = false) with hB_def
  have hB1 : B ≤ 1 := pmfProb_le_one _ _
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have h2B : 0 < 2 - B := by linarith
  have hu0 : 0 ≤ coinProbOne B := coinProbOne_nonneg hB1
  have hu : coinProbOne B < 33 / 80 := coinProbOne_lt_33_div_80 hBlo hB1
  have hcoin := coinLoop_cost_le a hb hK hcost
  simp only [← hB_def] at hcoin
  obtain ⟨S, hS, hS1, hS3⟩ := exists_walkChanges hu0 hu
  have hwalk := walk_cost_le a (ENNReal.ofReal b) hu hS
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (reciprocalTest_total_le hBlo hB1 hK hb))
  simp only [← hB_def] at hwalk
  set u := coinProbOne B
  set k := (K + b * B) * (2 / (2 - B))
  set c := (k + u * k + u ^ 2 * b) * (1 / (1 - u + u ^ 2)) with hc_def
  have h1u : 0 ≤ 1 - u := by linarith
  have hd : 0 < 1 - u + u ^ 2 := by nlinarith
  have hk : 0 ≤ k := by positivity
  have hc : 0 ≤ c := by positivity
  have hθ : 0 ≤ contractedTheta u := contractedTheta_nonneg hu0 (by linarith)
  have hwalk' : ∀ {s : ℕ × ℕ} {x : ℝ}, 0 ≤ x → S s ≤ ENNReal.ofReal x →
      costExp a (ENNReal.ofReal b) (loopPMF true (walkStep 𝒪) s) (fun _ => 0) ≤
        ENNReal.ofReal (b + c * x + b * (11 / 2 * (s.1 : ℝ) * (s.2 + 1 : ℝ))) :=
    fun {s x} hx hSx => by
    refine (hwalk s).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hb, bitPotential]
    refine add_le_add ?_ le_rfl
    rw [ENNReal.ofReal_add hb (by positivity), ENNReal.ofReal_mul hc, hc_def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hu0, ENNReal.ofReal_mul (by positivity : 0 ≤ u ^ 2)]
    gcongr
  have h1 := hwalk' (by positivity) hS1
  have h3 := hwalk' (by positivity) hS3
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, mul_one,
    one_add_one_eq_two] at h1 h3
  rw [show (11 : ℝ) / 2 * 3 * 2 = 33 by norm_num] at h3
  rw [costExp_reciprocalTest, ← hB_def, inv_two_eq_ofReal]
  simp only [zero_add]
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [ENNReal.ofReal_add hb (by positivity), ENNReal.ofReal_mul hhalf,
    ENNReal.ofReal_add hk (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hu0, ENNReal.ofReal_mul h1u, ENNReal.ofReal_add hb (by positivity),
    ENNReal.ofReal_mul hhalf]
  gcongr

/-- **Lemma 6.5** (`lem:samp-reciprocal-test`) for the execution `reciprocalTestCosted 𝒪` of
**Algorithm 6**: if `𝒪` returns independent bits with `B = Pr[𝒪 = 0] ≥ exp(-3/10)`, then the
returned bit equals `1` with probability `1 / (2 B)`, and the expected queries and steps are at
most those of `3 / B` calls to `𝒪` plus `10` additional steps. -/
theorem reciprocalTestCosted_spec (𝒪 : CostedPMF Bool)
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ pmfProb 𝒪 (fun z => z.val = false))
    (hfin : HasFiniteCost 𝒪) :
    ReciprocalTestCostedSpec 𝒪 := by
  have hBpos := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hq := reciprocalTest_cost_le 1 le_rfl (pmfExpQueries_nonneg 𝒪) hBlo
    (by rw [ENNReal.ofReal_zero, hfin.costExp_queries])
  have ht := reciprocalTest_cost_le 0 zero_le_one (pmfExpSteps_nonneg 𝒪) hBlo
    (by rw [ENNReal.ofReal_one, hfin.costExp_steps])
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hq
  rw [ENNReal.ofReal_one, mul_one] at ht
  have hq0 := pmfExpQueries_nonneg 𝒪
  have ht0 := pmfExpSteps_nonneg 𝒪
  exact
    { acceptProb := reciprocalTest_acceptProb hBlo
      finiteCost := hasFiniteCost_of_costExp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
      expQueries_le := pmfExpQueries_le_of_costExp_le (by positivity) hq
      expSteps_le := pmfExpSteps_le_of_costExp_le (by positivity) ht }

/-- Run the same oracle with one query per invocation. This projection keeps its bit and
counts calls irrespective of how many underlying CSP evaluations it used. -/
@[expose] noncomputable def countInvocations (𝒪 : CostedPMF Bool) : CostedPMF Bool :=
  addCost 1 0 (costDraw 0 (𝒪.map CostedOutcome.val))

/-- Lemma 6.5 with the query counter set to the number of calls of the input procedure.
The second counter then measures just the additional work of the factory. -/
theorem reciprocalTestCosted_calls (𝒪 : CostedPMF Bool)
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ pmfProb 𝒪 (fun z => z.val = false)) :
    let μ := reciprocalTestCosted (countInvocations 𝒪)
    pmfProb μ (fun z => z.val = true) = 1 / (2 * pmfProb 𝒪 (fun z => z.val = false)) ∧
      HasFiniteCost μ ∧ pmfExpQueries μ ≤ 3 / pmfProb 𝒪 (fun z => z.val = false) ∧
      pmfExpSteps μ ≤ 10 := by
  intro μ
  have hB : pmfProb (countInvocations 𝒪) (fun z => z.val = false) =
      pmfProb 𝒪 (fun z => z.val = false) := by
    rw [countInvocations, addCost, costDraw, pmfProb_map, pmfProb_map, pmfProb_map]
  have hq : costExp 1 0 (countInvocations 𝒪) (fun _ => 0) = 1 := by
    simp [countInvocations, costExp_addCost, costExp_costDraw]
  have ht : costExp 0 1 (countInvocations 𝒪) (fun _ => 0) = 0 := by
    simp [countInvocations, costExp_addCost, costExp_costDraw]
  have hfin : HasFiniteCost (countInvocations 𝒪) := hasFiniteCost_of_costExp
    (by rw [hq]; exact ENNReal.one_ne_top) (by rw [ht]; exact ENNReal.zero_ne_top)
  have h := reciprocalTestCosted_spec (countInvocations 𝒪) (hB.symm ▸ hBlo) hfin
  have hq' : pmfExpQueries (countInvocations 𝒪) = 1 := by
    rw [hfin.costExp_queries] at hq
    simpa only [ENNReal.toReal_ofReal (pmfExpQueries_nonneg _), ENNReal.toReal_one] using
      congrArg ENNReal.toReal hq
  have ht' : pmfExpSteps (countInvocations 𝒪) = 0 := by
    rw [hfin.costExp_steps] at ht
    simpa only [ENNReal.toReal_ofReal (pmfExpSteps_nonneg _), ENNReal.toReal_zero] using
      congrArg ENNReal.toReal ht
  exact ⟨hB ▸ h.acceptProb, h.finiteCost, by simpa only [hB, hq', mul_one] using h.expQueries_le,
    by simpa only [ht', mul_zero, zero_add] using h.expSteps_le⟩

/-! ### The joint return and call-count law of the local procedure -/

/-- Record the returned bit together with the number of actual calls to the input oracle. -/
@[expose] noncomputable def coinInvocationLaw (𝒪 : CostedPMF Bool) : PMF (Bool × ℕ) :=
  (coinLoop (countInvocations 𝒪)).map fun z => (z.val, z.queries)

private lemma coinInvocationLaw_unfold (𝒪 : CostedPMF Bool) (g : Bool × ℕ → ℝ≥0∞) :
    ∑' p, coinInvocationLaw 𝒪 p * g p =
      ENNReal.ofReal (1 - pmfProb 𝒪 (fun z => z.val = false)) * g (true, 1) +
        ENNReal.ofReal (pmfProb 𝒪 (fun z => z.val = false)) *
          (2⁻¹ * (g (false, 1) + ∑' p, coinInvocationLaw 𝒪 p * g (p.1, p.2 + 1))) := by
  let K := Sum.elim costPure (fun _ : Unit => coinLoop (countInvocations 𝒪))
  let H := fun o : Bool => if o then g (true, 1)
    else 2⁻¹ * (g (false, 1) + ∑' p, coinInvocationLaw 𝒪 p * g (p.1, p.2 + 1))
  calc
    _ = costExp 0 0 𝒪 H := by
      have hloop : coinLoop (countInvocations 𝒪) =
          costBind (coinStep (countInvocations 𝒪) ()) K :=
        loopPMF_unfold true (fun _ => coinLoop_terminates (countInvocations 𝒪)) ()
      rw [coinInvocationLaw, tsum_map_mul, hloop, coinStep, costBind_assoc, costBind,
        tsum_bind_mul, countInvocations, addCost, tsum_map_mul, costDraw, tsum_map_mul,
        tsum_map_mul, costExp]
      refine tsum_congr fun z => congrArg (fun r => 𝒪 z * r) ?_
      simp only [zero_mul, zero_add, addCost, tsum_map_mul, H]
      cases z.val
      · simp only [Bool.false_eq_true, ↓reduceIte, costBind, tsum_bind_mul,
          fairBit, costDraw, tsum_map_mul, tsum_bool, uniformPMF_apply, Fintype.card_bool,
          Nat.cast_ofNat]
        simp only [addCost, tsum_map_mul, costPure,
          tsum_pure_mul, K, Sum.elim_inl, Sum.elim_inr, coinInvocationLaw, Nat.add_zero,
          Nat.zero_add]
        rw [mul_add, add_comm]
      · rw [ite_eq_left rfl, costBind_pure_left, show K (Sum.inl true) = costPure true from rfl,
          costPure, tsum_pure_mul, ite_eq_left rfl]
    _ = _ := by
      rw [costExp_bool, costExp_zero_const, zero_add, pmfProb_true_add_false]
      rfl

private lemma coinInvocationLaw_apply (𝒪 : CostedPMF Bool) (b : Bool) (n : ℕ) :
    coinInvocationLaw 𝒪 (b, n) =
      ENNReal.ofReal (1 - pmfProb 𝒪 (fun z => z.val = false)) *
        (if (true, 1) = (b, n) then 1 else 0) +
      ENNReal.ofReal (pmfProb 𝒪 (fun z => z.val = false)) *
        (2⁻¹ * ((if (false, 1) = (b, n) then 1 else 0) +
          ∑' p : Bool × ℕ, coinInvocationLaw 𝒪 p *
            (if (p.1, p.2 + 1) = (b, n) then 1 else 0))) := by
  rw [← coinInvocationLaw_unfold 𝒪 (fun p => if p = (b, n) then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq]

/-- The closed formula for the joint distribution of the result and call count follows
from the executed loop, including the dependence between these two observations. -/
theorem coinLoop_invocations_eq (𝒪 : CostedPMF Bool)
    (hB : 0 < pmfProb 𝒪 (fun z => z.val = false)) :
    coinInvocationLaw 𝒪 =
      coinPMF (pmfProb 𝒪 (fun z => z.val = false)) hB (pmfProb_le_one _ _) := by
  set B := pmfProb 𝒪 (fun z => z.val = false)
  have h0 (b : Bool) : coinInvocationLaw 𝒪 (b, 0) = 0 := by
    rw [coinInvocationLaw_apply]
    simp
  have hs (b : Bool) (n : ℕ) : coinInvocationLaw 𝒪 (b, n + 1) =
      ENNReal.ofReal (1 - B) * (if (true, 1) = (b, n + 1) then 1 else 0) +
        ENNReal.ofReal (B / 2) *
          ((if (false, 1) = (b, n + 1) then 1 else 0) + coinInvocationLaw 𝒪 (b, n)) := by
    have h (p : Bool × ℕ) : (p.1, p.2 + 1) = (b, n + 1) ↔ p = (b, n) := by
      cases p
      simp
    rw [coinInvocationLaw_apply, ← mul_assoc, inv_two_eq_ofReal, ← ENNReal.ofReal_mul hB.le,
      mul_one_div]
    simp only [h, mul_ite, mul_one, mul_zero, tsum_ite_eq, B]
  refine PMF.ext fun ⟨b, n⟩ => ?_
  cases n with
  | zero => rw [h0, coinPMF_zero]
  | succ n =>
    induction n with
    | zero =>
      rw [hs, h0]
      cases b <;> simp [coinPMF_true_succ, coinPMF_false_succ, B]
    | succ n ih =>
      rw [hs, ih]
      have hn : 1 ≠ n + 1 + 1 := by omega
      simp only [Prod.mk.injEq, hn, and_false, ↓reduceIte, mul_zero, zero_add]
      cases b <;> simp only [coinPMF_true_succ, coinPMF_false_succ] <;>
        rw [← ENNReal.ofReal_mul (show 0 ≤ B / 2 by positivity)] <;>
        congr 1 <;> unfold B <;> ring

end ReciprocalTestSpec

end Papers.arxiv_2608_08616
