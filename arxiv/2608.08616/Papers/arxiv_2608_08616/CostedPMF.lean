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

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost-Tracked Discrete Distributions and Moment Calculus

This module provides the discrete cost-tracked distribution API
`CostedPMF α := PMF (α × ℕ × ℕ)` used across Sections 5 and 6 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. Expectation, second moment, event probability, nonzero probability, expected oracle queries,
   expected time steps, and `HasFiniteMoments`.
2. Monadic composition (`costPure`, `addCost`, `costMap`, `costBind`), tower-property lemmas
   (`pmfExp_map_nonneg`, `pmfExp_map_of_abs`, `pmfExp_bind_nonneg`, `pmfExp_bind_of_abs`),
   discrete Markov (`pmf_markov`), and discrete Chebyshev (`pmf_chebyshev`).
3. Independent products (`costMul`, `costProdList`) and i.i.d. batch averages
   (`costIidSum`, `costIidAvg`, `costIidAvg_moments`).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Cost-Tracked PMFs and Moments -/

section CostedPMFAPI

/-- A discrete randomized procedure outputting `(value, oracleQueries, timeSteps)`. -/
abbrev CostedPMF (α : Type*) : Type _ :=
  PMF (α × ℕ × ℕ)

/-- Pure zero-cost distribution returning `a`. -/
@[expose] noncomputable def costPure {α : Type*} (a : α) : CostedPMF α :=
  PMF.pure (a, 0, 0)

/-- Add deterministic `(dq, dt)` oracle/time cost to a `CostedPMF`. -/
@[expose] noncomputable def addCost {α : Type*} (dq dt : ℕ) (μ : CostedPMF α) : CostedPMF α :=
  μ.map fun s => (s.1, s.2.1 + dq, s.2.2 + dt)

/-- Map the output value of a `CostedPMF`, adding `dt` extra time steps. -/
@[expose] noncomputable def costMap {α β : Type*} (dt : ℕ) (f : α → β) (μ : CostedPMF α) :
    CostedPMF β :=
  μ.map fun s => (f s.1, s.2.1, s.2.2 + dt)

/-- Sequential independent composition of `CostedPMF`s, summing oracle queries and time steps. -/
@[expose] noncomputable def costBind {α β : Type*} (μ : CostedPMF α) (f : α → CostedPMF β) :
    CostedPMF β :=
  μ.bind fun s => addCost s.2.1 s.2.2 (f s.1)

/-- Real-valued expectation `∑' x, (μ x).toReal * f x` of a function `f` under a `PMF`. -/
@[expose] noncomputable def pmfExp {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' x : α, (μ x).toReal * f x

open scoped Classical in
/-- Event probability `Pr_{x ~ μ}[P x]` as a real number in `[0, 1]`. -/
@[expose] noncomputable def pmfProb {α : Type*} (μ : PMF α) (P : α → Prop) : ℝ :=
  pmfExp μ (fun x => if P x then (1 : ℝ) else 0)

/-- Real-valued mean `E[Y]` of a real-valued `CostedPMF`. -/
@[expose] noncomputable def pmfMean (μ : CostedPMF ℝ) : ℝ :=
  pmfExp μ (fun x => x.1)

/-- Second moment `E[Y^2]` of a real-valued `CostedPMF`. -/
@[expose] noncomputable def pmfSecondMoment (μ : CostedPMF ℝ) : ℝ :=
  pmfExp μ (fun x => x.1 ^ 2)

/-- Nonzero output probability `τ = Pr[Y ≠ 0]`. -/
@[expose] noncomputable def pmfNonzeroProb (μ : CostedPMF ℝ) : ℝ :=
  pmfProb μ (fun x => x.1 ≠ 0)

/-- Expected oracle queries `E[q]`. -/
@[expose] noncomputable def pmfExpQueries {α : Type*} (μ : CostedPMF α) : ℝ :=
  pmfExp μ (fun x => (x.2.1 : ℝ))

/-- Expected time steps `E[t]`. -/
@[expose] noncomputable def pmfExpSteps {α : Type*} (μ : CostedPMF α) : ℝ :=
  pmfExp μ (fun x => (x.2.2 : ℝ))

/-- Bundle stating that `μ : CostedPMF ℝ` has finite second moment and finite expected costs. -/
structure HasFiniteMoments (μ : CostedPMF ℝ) : Prop where
  /-- Finite second moment `∑' x, (μ x).toReal * x.1^2`. -/
  summable_sq : Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * x.1 ^ 2)
  /-- Finite expected oracle queries. -/
  summable_queries : Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * (x.2.1 : ℝ))
  /-- Finite expected time steps. -/
  summable_steps : Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * (x.2.2 : ℝ))

lemma pmf_toReal_summable {α : Type*} (μ : PMF α) : Summable (fun x : α => (μ x).toReal) :=
  ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)

lemma pmf_toReal_tsum {α : Type*} (μ : PMF α) : ∑' x : α, (μ x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => μ.apply_ne_top x), μ.tsum_coe, ENNReal.toReal_one]

lemma pmf_toReal_nonneg {α : Type*} (μ : PMF α) (x : α) : 0 ≤ (μ x).toReal :=
  ENNReal.toReal_nonneg

lemma pmf_toReal_le_one {α : Type*} (μ : PMF α) (x : α) : (μ x).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)).trans_eq ENNReal.toReal_one

lemma HasFiniteMoments.summable_abs {μ : CostedPMF ℝ} (h : HasFiniteMoments μ) :
    Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * |x.1|) := by
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun x => ?_) ((pmf_toReal_summable μ).add h.summable_sq)
  have h1 : |x.1| ≤ 1 + x.1 ^ 2 := by
    rcases le_total 0 x.1 with hx | hx
    · rw [abs_of_nonneg hx]; nlinarith
    · rw [abs_of_nonpos hx]; nlinarith
  have := mul_le_mul_of_nonneg_left h1 (pmf_toReal_nonneg μ x)
  linarith

lemma HasFiniteMoments.summable_val {μ : CostedPMF ℝ} (h : HasFiniteMoments μ) :
    Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * x.1) := by
  refine Summable.of_norm ?_
  have hnorm : ∀ x : ℝ × ℕ × ℕ, ‖(μ x).toReal * x.1‖ = (μ x).toReal * |x.1| :=
    fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hnorm]
  exact h.summable_abs

open scoped Classical in
private lemma pmf_indicator_summable {α : Type*} (μ : PMF α) (P : α → Prop) :
    Summable (fun x : α => (μ x).toReal * (if P x then (1 : ℝ) else 0)) := by
  refine Summable.of_nonneg_of_le
    (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    (fun x => ?_) (pmf_toReal_summable μ)
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact ENNReal.toReal_nonneg

lemma pmfProb_nonneg {α : Type*} (μ : PMF α) (P : α → Prop) : 0 ≤ pmfProb μ P := by
  unfold pmfProb pmfExp
  refine tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split_ifs <;> norm_num

lemma pmfProb_le_one {α : Type*} (μ : PMF α) (P : α → Prop) : pmfProb μ P ≤ 1 := by
  calc pmfProb μ P
      ≤ ∑' x : α, (μ x).toReal := by
        unfold pmfProb pmfExp
        refine (pmf_indicator_summable μ P).tsum_le_tsum (fun x => ?_) (pmf_toReal_summable μ)
        dsimp only
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact ENNReal.toReal_nonneg
    _ = 1 := pmf_toReal_tsum μ

lemma pmfProb_compl {α : Type*} (μ : PMF α) (P : α → Prop) :
    pmfProb μ (fun x => ¬P x) = 1 - pmfProb μ P := by
  have hadd : pmfProb μ P + pmfProb μ (fun x => ¬P x) = 1 := by
    calc pmfProb μ P + pmfProb μ (fun x => ¬P x)
        = ∑' x : α, (μ x).toReal := by
          unfold pmfProb pmfExp
          dsimp only
          rw [← (pmf_indicator_summable μ P).tsum_add
            (pmf_indicator_summable μ (fun x => ¬P x))]
          refine tsum_congr fun x => ?_
          by_cases h : P x <;> simp [h]
      _ = 1 := pmf_toReal_tsum μ
  linarith

lemma pmfProb_union_le {α : Type*} (μ : PMF α) (P Q : α → Prop) :
    pmfProb μ (fun x => P x ∨ Q x) ≤ pmfProb μ P + pmfProb μ Q := by
  unfold pmfProb pmfExp
  dsimp only
  have hsP := pmf_indicator_summable μ P
  have hsQ := pmf_indicator_summable μ Q
  have hsPQ := pmf_indicator_summable μ (fun x => P x ∨ Q x)
  rw [← hsP.tsum_add hsQ]
  refine hsPQ.tsum_le_tsum (fun x => ?_) (hsP.add hsQ)
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ, ENNReal.toReal_nonneg]

/-- Discrete Markov's inequality for `PMF`. -/
theorem pmf_markov {α : Type*} (μ : PMF α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hsumm : Summable (fun x => (μ x).toReal * f x)) {a : ℝ} (ha : 0 < a) :
    pmfProb μ (fun x => a ≤ f x) ≤ pmfExp μ f / a := by
  rw [le_div_iff₀ ha]
  unfold pmfProb pmfExp
  dsimp only
  have hsP := pmf_indicator_summable μ (fun x => a ≤ f x)
  rw [← tsum_mul_right]
  refine (hsP.mul_right a).tsum_le_tsum (fun x => ?_) hsumm
  by_cases h : a ≤ f x
  · simp only [h, ↓reduceIte, mul_one]
    exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
  · simp only [h, ↓reduceIte, mul_zero, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hf x)

/-- Discrete Chebyshev's inequality for `CostedPMF ℝ`. -/
theorem pmf_chebyshev (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ) {t : ℝ} (ht : 0 < t) :
    pmfProb μ (fun x => t ≤ |x.1 - pmfMean μ|) ≤
      (pmfSecondMoment μ - (pmfMean μ) ^ 2) / t ^ 2 := by
  set m := pmfMean μ
  have hexpand : (fun x : ℝ × ℕ × ℕ => (μ x).toReal * (x.1 - m) ^ 2) =
      fun x => (μ x).toReal * x.1 ^ 2 - (2 * m) * ((μ x).toReal * x.1) +
        m ^ 2 * (μ x).toReal := by
    ext x; ring
  have hsq_summ : Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * (x.1 - m) ^ 2) := by
    rw [hexpand]
    exact (hfin.summable_sq.sub (hfin.summable_val.mul_left (2 * m))).add
      ((pmf_toReal_summable μ).mul_left (m ^ 2))
  have hvar_eq : pmfExp μ (fun x => (x.1 - m) ^ 2) = pmfSecondMoment μ - m ^ 2 := by
    unfold pmfSecondMoment pmfExp
    rw [hexpand,
      (hfin.summable_sq.sub (hfin.summable_val.mul_left (2 * m))).tsum_add
        ((pmf_toReal_summable μ).mul_left (m ^ 2)),
      hfin.summable_sq.tsum_sub (hfin.summable_val.mul_left (2 * m)),
      tsum_mul_left, tsum_mul_left, pmf_toReal_tsum μ]
    change _ - 2 * m * pmfMean μ + m ^ 2 * 1 = _
    simp only [m]; ring
  have hmarkov := pmf_markov μ (f := fun x => (x.1 - m) ^ 2) (fun _ => sq_nonneg _) hsq_summ
    (pow_pos ht 2)
  rw [hvar_eq] at hmarkov
  refine le_trans ?_ hmarkov
  have hiff : ∀ x : ℝ × ℕ × ℕ, t ≤ |x.1 - m| ↔ t ^ 2 ≤ (x.1 - m) ^ 2 := fun x => by
    constructor
    · intro h; nlinarith [abs_nonneg (x.1 - m), sq_abs (x.1 - m)]
    · intro h
      have hsq : t ^ 2 ≤ |x.1 - m| ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (x.1 - m)]
  unfold pmfProb pmfExp
  refine le_of_eq (tsum_congr fun x => ?_)
  by_cases h : t ≤ |x.1 - m|
  · simp [h, (hiff x).mp h]
  · have h' : ¬(t ^ 2 ≤ (x.1 - m) ^ 2) := mt (hiff x).mpr h
    simp [h, h']

private lemma max_add_max_neg (r : ℝ) : max r 0 + max (-r) 0 = |r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

private lemma max_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Nonneg `pmfExp` under `PMF.map` equals `pmfExp` of composition. -/
lemma pmfExp_map_nonneg {α β : Type*} (μ : PMF α) (g : α → β) {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) (hsumm : Summable (fun a => (μ a).toReal * f (g a))) :
    Summable (fun b => (μ.map g b).toReal * f b) ∧
    pmfExp (μ.map g) f = pmfExp μ (f ∘ g) := by
  have heq_enn : ∑' b : β, (μ.map g b) * ENNReal.ofReal (f b) =
      ∑' a : α, μ a * ENNReal.ofReal (f (g a)) := by
    simp only [PMF.map_apply]
    conv_lhs =>
      arg 1; ext b
      rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single (g a)]
    · simp
    · intro b hb; simp [hb]
  have hne_top : ∑' a : α, μ a * ENNReal.ofReal (f (g a)) ≠ ⊤ := by
    have h1 : ∑' a : α, μ a * ENNReal.ofReal (f (g a)) =
        ENNReal.ofReal (∑' a : α, (μ a).toReal * f (g a)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun a => mul_nonneg ENNReal.toReal_nonneg (hf (g a))) hsumm]
      refine tsum_congr fun a => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    rw [h1]; exact ENNReal.ofReal_ne_top
  have hne_top_b : ∑' b : β, (μ.map g b) * ENNReal.ofReal (f b) ≠ ⊤ := heq_enn ▸ hne_top
  have hsumm_b : Summable (fun b : β => (μ.map g b).toReal * f b) := by
    refine (ENNReal.summable_toReal hne_top_b).congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf b)]
  refine ⟨hsumm_b, ?_⟩
  unfold pmfExp
  have hL : ∑' b : β, (μ.map g b).toReal * f b =
      (∑' b : β, (μ.map g b) * ENNReal.ofReal (f b)).toReal := by
    rw [ENNReal.tsum_toReal_eq
      (fun b => ENNReal.mul_ne_top ((μ.map g).apply_ne_top b) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf b)]
  have hR : ∑' a : α, (μ a).toReal * f (g a) =
      (∑' a : α, μ a * ENNReal.ofReal (f (g a))).toReal := by
    rw [ENNReal.tsum_toReal_eq
      (fun a => ENNReal.mul_ne_top (μ.apply_ne_top a) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf (g a))]
  rw [hL, heq_enn, ← hR]; rfl

/-- Signed `pmfExp` under `PMF.map` when `|f ∘ g|` has finite expectation. -/
lemma pmfExp_map_of_abs {α β : Type*} (μ : PMF α) (g : α → β) {f : β → ℝ}
    (habs : Summable (fun a => (μ a).toReal * |f (g a)|)) :
    Summable (fun b => (μ.map g b).toReal * |f b|) ∧
    pmfExp (μ.map g) f = pmfExp μ (f ∘ g) := by
  let fp : β → ℝ := fun b => max (f b) 0
  let fm : β → ℝ := fun b => max (-f b) 0
  have hfp_le : ∀ a, (μ a).toReal * fp (g a) ≤ (μ a).toReal * |f (g a)| := fun a =>
    mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg
  have hfm_le : ∀ a, (μ a).toReal * fm (g a) ≤ (μ a).toReal * |f (g a)| := fun a =>
    mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg
  have hsp : Summable (fun a => (μ a).toReal * fp (g a)) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)) hfp_le habs
  have hsm : Summable (fun a => (μ a).toReal * fm (g a)) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)) hfm_le habs
  obtain ⟨hsp_b, hep⟩ := pmfExp_map_nonneg μ g (f := fp) (fun _ => le_max_right _ _) hsp
  obtain ⟨hsm_b, hem⟩ := pmfExp_map_nonneg μ g (f := fm) (fun _ => le_max_right _ _) hsm
  have habs_b : Summable (fun b => (μ.map g b).toReal * |f b|) := by
    refine (hsp_b.add hsm_b).congr fun b => ?_
    change (μ.map g b).toReal * max (f b) 0 + (μ.map g b).toReal * max (-f b) 0 = _
    rw [← mul_add, max_add_max_neg]
  refine ⟨habs_b, ?_⟩
  unfold pmfExp at hep hem ⊢
  have hsub_b : (fun b => (μ.map g b).toReal * f b) =
      fun b => (μ.map g b).toReal * fp b - (μ.map g b).toReal * fm b := by
    ext b; dsimp only [fp, fm]; rw [← mul_sub, max_sub_max_neg]
  have hsub_a : (fun a => (μ a).toReal * f (g a)) =
      fun a => (μ a).toReal * fp (g a) - (μ a).toReal * fm (g a) := by
    ext a; dsimp only [fp, fm]; rw [← mul_sub, max_sub_max_neg]
  rw [hsub_b, hsp_b.tsum_sub hsm_b, hep, hem]
  change (∑' a, (μ a).toReal * fp (g a)) - (∑' a, (μ a).toReal * fm (g a)) = _
  rw [← hsp.tsum_sub hsm]
  exact tsum_congr fun a => (congrFun hsub_a a).symm

/-- Nonneg `pmfExp` under `PMF.bind`:
tower property `E_{b ~ μ.bind f}[h b] = E_{a ~ μ}[E_{b ~ f a}[h b]]`. -/
lemma pmfExp_bind_nonneg {α β : Type*} (μ : PMF α) (f : α → PMF β) {h : β → ℝ}
    (hh : ∀ b, 0 ≤ h b)
    (hinner : ∀ a, Summable (fun b => (f a b).toReal * h b))
    (houter : Summable (fun a => (μ a).toReal * pmfExp (f a) h)) :
    Summable (fun b => (μ.bind f b).toReal * h b) ∧
    pmfExp (μ.bind f) h = pmfExp μ (fun a => pmfExp (f a) h) := by
  have heq_enn : ∑' b : β, (μ.bind f b) * ENNReal.ofReal (h b) =
      ∑' a : α, μ a * (∑' b : β, f a b * ENNReal.ofReal (h b)) := by
    simp only [PMF.bind_apply]
    conv_lhs =>
      arg 1; ext b
      rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun b => mul_assoc _ _ _
  have hinner_nn : ∀ a : α, 0 ≤ pmfExp (f a) h := fun a =>
    tsum_nonneg fun b => mul_nonneg ENNReal.toReal_nonneg (hh b)
  have hinner_enn : ∀ a : α,
      ∑' b : β, f a b * ENNReal.ofReal (h b) = ENNReal.ofReal (pmfExp (f a) h) := fun a => by
    unfold pmfExp
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun b => mul_nonneg ENNReal.toReal_nonneg (hh b)) (hinner a)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((f a).apply_ne_top b)]
  have hne_top : ∑' a : α, μ a * (∑' b : β, f a b * ENNReal.ofReal (h b)) ≠ ⊤ := by
    simp_rw [hinner_enn]
    have h1 : ∑' a : α, μ a * ENNReal.ofReal (pmfExp (f a) h) =
        ENNReal.ofReal (∑' a : α, (μ a).toReal * pmfExp (f a) h) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun a => mul_nonneg ENNReal.toReal_nonneg (hinner_nn a)) houter]
      refine tsum_congr fun a => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    rw [h1]; exact ENNReal.ofReal_ne_top
  have hne_top_b : ∑' b : β, (μ.bind f b) * ENNReal.ofReal (h b) ≠ ⊤ := heq_enn ▸ hne_top
  have hsumm_b : Summable (fun b : β => (μ.bind f b).toReal * h b) := by
    refine (ENNReal.summable_toReal hne_top_b).congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh b)]
  refine ⟨hsumm_b, ?_⟩
  have hL : ∑' b : β, (μ.bind f b).toReal * h b =
      (∑' b : β, (μ.bind f b) * ENNReal.ofReal (h b)).toReal := by
    rw [ENNReal.tsum_toReal_eq
      (fun b => ENNReal.mul_ne_top ((μ.bind f).apply_ne_top b) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun b => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh b)]
  have hR : ∑' a : α, (μ a).toReal * pmfExp (f a) h =
      (∑' a : α, μ a * (∑' b : β, f a b * ENNReal.ofReal (h b))).toReal := by
    simp_rw [hinner_enn]
    rw [ENNReal.tsum_toReal_eq
      (fun a => ENNReal.mul_ne_top (μ.apply_ne_top a) ENNReal.ofReal_ne_top)]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hinner_nn a)]
  change (∑' b : β, (μ.bind f b).toReal * h b) = ∑' a : α, (μ a).toReal * pmfExp (f a) h
  rw [hL, heq_enn, ← hR]

/-- Signed `pmfExp` under `PMF.bind` when `|h|` has finite iterated expectation. -/
lemma pmfExp_bind_of_abs {α β : Type*} (μ : PMF α) (f : α → PMF β) {h : β → ℝ}
    (hinner : ∀ a, Summable (fun b => (f a b).toReal * |h b|))
    (houter : Summable (fun a => (μ a).toReal * pmfExp (f a) (fun b => |h b|))) :
    Summable (fun b => (μ.bind f b).toReal * |h b|) ∧
    pmfExp (μ.bind f) h = pmfExp μ (fun a => pmfExp (f a) h) := by
  let hp : β → ℝ := fun b => max (h b) 0
  let hm : β → ℝ := fun b => max (-h b) 0
  have hsp_in : ∀ a, Summable (fun b => (f a b).toReal * hp b) := fun a =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun b => mul_le_mul_of_nonneg_left
        (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg)
      (hinner a)
  have hsm_in : ∀ a, Summable (fun b => (f a b).toReal * hm b) := fun a =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun b => mul_le_mul_of_nonneg_left
        (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg)
      (hinner a)
  have hsp_out : Summable (fun a => (μ a).toReal * pmfExp (f a) hp) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun b =>
        mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)))
      (fun a => mul_le_mul_of_nonneg_left
        ((hsp_in a).tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left
          (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg) (hinner a))
        ENNReal.toReal_nonneg) houter
  have hsm_out : Summable (fun a => (μ a).toReal * pmfExp (f a) hm) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun b =>
        mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)))
      (fun a => mul_le_mul_of_nonneg_left
        ((hsm_in a).tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left
          (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg) (hinner a))
        ENNReal.toReal_nonneg) houter
  obtain ⟨hsp_b, hep⟩ :=
    pmfExp_bind_nonneg μ f (h := hp) (fun _ => le_max_right _ _) hsp_in hsp_out
  obtain ⟨hsm_b, hem⟩ :=
    pmfExp_bind_nonneg μ f (h := hm) (fun _ => le_max_right _ _) hsm_in hsm_out
  have habs_b : Summable (fun b => (μ.bind f b).toReal * |h b|) := by
    refine (hsp_b.add hsm_b).congr fun b => ?_
    change (μ.bind f b).toReal * max (h b) 0 + (μ.bind f b).toReal * max (-h b) 0 = _
    rw [← mul_add, max_add_max_neg]
  refine ⟨habs_b, ?_⟩
  have hL : pmfExp (μ.bind f) h = pmfExp (μ.bind f) hp - pmfExp (μ.bind f) hm := by
    unfold pmfExp
    rw [← hsp_b.tsum_sub hsm_b]
    refine tsum_congr fun b => ?_
    dsimp only [hp, hm]; rw [← mul_sub, max_sub_max_neg]
  rw [hL, hep, hem]
  change (∑' a, (μ a).toReal * pmfExp (f a) hp) - (∑' a, (μ a).toReal * pmfExp (f a) hm) =
    ∑' a, (μ a).toReal * pmfExp (f a) h
  rw [← hsp_out.tsum_sub hsm_out]
  refine tsum_congr fun a => ?_
  have hinner_eq : pmfExp (f a) h = pmfExp (f a) hp - pmfExp (f a) hm := by
    unfold pmfExp
    rw [← (hsp_in a).tsum_sub (hsm_in a)]
    refine tsum_congr fun b => ?_
    dsimp only [hp, hm]; rw [← mul_sub, max_sub_max_neg]
  rw [hinner_eq]; ring

/-- Independent product of two real-valued `CostedPMF`s
(multiplying values, adding costs + `dt`). -/
@[expose] noncomputable def costMul (dt : ℕ) (μ₁ μ₂ : CostedPMF ℝ) : CostedPMF ℝ :=
  costBind μ₁ fun y₁ => costMap dt (fun y₂ => y₁ * y₂) μ₂

lemma costMul_moments (dt : ℕ) {μ₁ μ₂ : CostedPMF ℝ}
    (h₁ : HasFiniteMoments μ₁) (h₂ : HasFiniteMoments μ₂) :
    HasFiniteMoments (costMul dt μ₁ μ₂) ∧
    pmfMean (costMul dt μ₁ μ₂) = pmfMean μ₁ * pmfMean μ₂ ∧
    pmfSecondMoment (costMul dt μ₁ μ₂) = pmfSecondMoment μ₁ * pmfSecondMoment μ₂ ∧
    pmfExpQueries (costMul dt μ₁ μ₂) = pmfExpQueries μ₁ + pmfExpQueries μ₂ ∧
    pmfExpSteps (costMul dt μ₁ μ₂) = pmfExpSteps μ₁ + pmfExpSteps μ₂ + (dt : ℝ) := by
  let step (x y : ℝ × ℕ × ℕ) : ℝ × ℕ × ℕ :=
    (x.1 * y.1, y.2.1 + x.2.1, y.2.2 + dt + x.2.2)
  let g : ℝ × ℕ × ℕ → CostedPMF ℝ := fun x =>
    addCost x.2.1 x.2.2 (costMap dt (fun y₂ => x.1 * y₂) μ₂)
  have hg : ∀ x, g x = μ₂.map (step x) := fun x => by
    simp only [g, addCost, costMap, PMF.map_comp, step]; rfl
  have hdef : costMul dt μ₁ μ₂ = μ₁.bind g := rfl
  have hinner_sq : ∀ x : ℝ × ℕ × ℕ,
      Summable (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * (x.1 * y.1) ^ 2) := fun x => by
    have : (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * (x.1 * y.1) ^ 2) =
        fun y => x.1 ^ 2 * ((μ₂ y).toReal * y.1 ^ 2) := by ext y; ring
    rw [this]; exact h₂.summable_sq.mul_left _
  have hinner_sq_val : ∀ x : ℝ × ℕ × ℕ,
      pmfExp (g x) (fun z => z.1 ^ 2) = x.1 ^ 2 * pmfSecondMoment μ₂ := fun x => by
    rw [hg x]
    have hmap := pmfExp_map_nonneg μ₂ (step x) (f := fun z => z.1 ^ 2)
      (fun _ => sq_nonneg _) (hinner_sq x)
    rw [hmap.2]
    unfold pmfSecondMoment pmfExp
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by dsimp only [Function.comp_apply, step]; ring
  have hbind_sq := pmfExp_bind_nonneg μ₁ g (h := fun z => z.1 ^ 2) (fun _ => sq_nonneg _)
    (fun x => by
      rw [hg x]
      exact (pmfExp_map_nonneg μ₂ (step x) (f := fun z => z.1 ^ 2)
        (fun _ => sq_nonneg _) (hinner_sq x)).1)
    (by
      simp_rw [hinner_sq_val]
      have : (fun x : ℝ × ℕ × ℕ => (μ₁ x).toReal * (x.1 ^ 2 * pmfSecondMoment μ₂)) =
          fun x => pmfSecondMoment μ₂ * ((μ₁ x).toReal * x.1 ^ 2) := by ext x; ring
      rw [this]; exact h₁.summable_sq.mul_left _)
  -- First moment via `pmfExp_bind_of_abs`:
  have hinner_abs : ∀ x : ℝ × ℕ × ℕ,
      Summable (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * |x.1 * y.1|) := fun x => by
    have : (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * |x.1 * y.1|) =
        fun y => |x.1| * ((μ₂ y).toReal * |y.1|) := by ext y; rw [abs_mul]; ring
    rw [this]; exact h₂.summable_abs.mul_left _
  have hinner_abs_val : ∀ x : ℝ × ℕ × ℕ,
      pmfExp (g x) (fun z => |z.1|) = |x.1| * pmfExp μ₂ (fun y => |y.1|) := fun x => by
    rw [hg x]
    have hmap := pmfExp_map_nonneg μ₂ (step x) (f := fun z => |z.1|)
      (fun _ => abs_nonneg _) (hinner_abs x)
    rw [hmap.2]
    unfold pmfExp
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by dsimp only [Function.comp_apply, step]; rw [abs_mul]; ring
  have hinner_val : ∀ x : ℝ × ℕ × ℕ,
      pmfExp (g x) (fun z => z.1) = x.1 * pmfMean μ₂ := fun x => by
    rw [hg x]
    have hmap := pmfExp_map_of_abs μ₂ (step x) (f := fun z => z.1) (hinner_abs x)
    rw [hmap.2]
    unfold pmfMean pmfExp
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by dsimp only [Function.comp_apply, step]; ring
  have hbind_val := pmfExp_bind_of_abs μ₁ g (h := fun z => z.1)
    (fun x => by
      rw [hg x]
      exact (pmfExp_map_of_abs μ₂ (step x) (f := fun z => z.1) (hinner_abs x)).1)
    (by
      simp_rw [hinner_abs_val]
      have : (fun x : ℝ × ℕ × ℕ =>
            (μ₁ x).toReal * (|x.1| * pmfExp μ₂ (fun y => |y.1|))) =
          fun x => pmfExp μ₂ (fun y => |y.1|) * ((μ₁ x).toReal * |x.1|) := by ext x; ring
      rw [this]; exact h₁.summable_abs.mul_left _)
  -- Expected queries:
  have hinner_q : ∀ x : ℝ × ℕ × ℕ,
      Summable (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * ((y.2.1 + x.2.1 : ℕ) : ℝ)) :=
    fun x => by
      have : (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * ((y.2.1 + x.2.1 : ℕ) : ℝ)) =
          fun y => (μ₂ y).toReal * (y.2.1 : ℝ) + (x.2.1 : ℝ) * (μ₂ y).toReal := by
        ext y; push_cast; ring
      rw [this]; exact h₂.summable_queries.add ((pmf_toReal_summable μ₂).mul_left _)
  have hinner_q_val : ∀ x : ℝ × ℕ × ℕ,
      pmfExp (g x) (fun z => (z.2.1 : ℝ)) = (x.2.1 : ℝ) + pmfExpQueries μ₂ := fun x => by
    rw [hg x]
    have hmap := pmfExp_map_nonneg μ₂ (step x) (f := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) (hinner_q x)
    rw [hmap.2]
    unfold pmfExpQueries pmfExp
    have heq : (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * ((y.2.1 + x.2.1 : ℕ) : ℝ)) =
        fun y => (μ₂ y).toReal * (y.2.1 : ℝ) + (x.2.1 : ℝ) * (μ₂ y).toReal := by
      ext y; push_cast; ring
    dsimp only [Function.comp_apply, step]
    rw [heq, h₂.summable_queries.tsum_add ((pmf_toReal_summable μ₂).mul_left _), tsum_mul_left,
      pmf_toReal_tsum μ₂, mul_one]; ring
  have hbind_q := pmfExp_bind_nonneg μ₁ g (h := fun z => (z.2.1 : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun x => by
      rw [hg x]
      exact (pmfExp_map_nonneg μ₂ (step x) (f := fun z => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hinner_q x)).1)
    (by
      simp_rw [hinner_q_val]
      have : (fun x : ℝ × ℕ × ℕ =>
            (μ₁ x).toReal * ((x.2.1 : ℝ) + pmfExpQueries μ₂)) =
          fun x => (μ₁ x).toReal * (x.2.1 : ℝ) + pmfExpQueries μ₂ * (μ₁ x).toReal := by
        ext x; ring
      rw [this]; exact h₁.summable_queries.add ((pmf_toReal_summable μ₁).mul_left _))
  -- Expected steps:
  have hinner_t : ∀ x : ℝ × ℕ × ℕ,
      Summable (fun y : ℝ × ℕ × ℕ =>
        (μ₂ y).toReal * ((y.2.2 + dt + x.2.2 : ℕ) : ℝ)) :=
    fun x => by
      have : (fun y : ℝ × ℕ × ℕ => (μ₂ y).toReal * ((y.2.2 + dt + x.2.2 : ℕ) : ℝ)) =
          fun y => (μ₂ y).toReal * (y.2.2 : ℝ) +
            ((x.2.2 : ℝ) + (dt : ℝ)) * (μ₂ y).toReal := by
        ext y; push_cast; ring
      rw [this]; exact h₂.summable_steps.add ((pmf_toReal_summable μ₂).mul_left _)
  have hinner_t_val : ∀ x : ℝ × ℕ × ℕ,
      pmfExp (g x) (fun z => (z.2.2 : ℝ)) = (x.2.2 : ℝ) + pmfExpSteps μ₂ + (dt : ℝ) :=
    fun x => by
      rw [hg x]
      have hmap := pmfExp_map_nonneg μ₂ (step x) (f := fun z => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hinner_t x)
      rw [hmap.2]
      unfold pmfExpSteps pmfExp
      have heq : (fun y : ℝ × ℕ × ℕ =>
            (μ₂ y).toReal * ((y.2.2 + dt + x.2.2 : ℕ) : ℝ)) =
          fun y => (μ₂ y).toReal * (y.2.2 : ℝ) +
            ((x.2.2 : ℝ) + (dt : ℝ)) * (μ₂ y).toReal := by
        ext y; push_cast; ring
      dsimp only [Function.comp_apply, step]
      rw [heq, h₂.summable_steps.tsum_add ((pmf_toReal_summable μ₂).mul_left _), tsum_mul_left,
        pmf_toReal_tsum μ₂, mul_one]; ring
  have hbind_t := pmfExp_bind_nonneg μ₁ g (h := fun z => (z.2.2 : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun x => by
      rw [hg x]
      exact (pmfExp_map_nonneg μ₂ (step x) (f := fun z => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hinner_t x)).1)
    (by
      simp_rw [hinner_t_val]
      have : (fun x : ℝ × ℕ × ℕ =>
            (μ₁ x).toReal * ((x.2.2 : ℝ) + pmfExpSteps μ₂ + (dt : ℝ))) =
          fun x => (μ₁ x).toReal * (x.2.2 : ℝ) +
            (pmfExpSteps μ₂ + (dt : ℝ)) * (μ₁ x).toReal := by
        ext x; ring
      rw [this]; exact h₁.summable_steps.add ((pmf_toReal_summable μ₁).mul_left _))
  rw [hdef]
  refine ⟨⟨hbind_sq.1, hbind_q.1, hbind_t.1⟩, ?_, ?_, ?_, ?_⟩
  · change pmfExp (μ₁.bind g) (fun z => z.1) = pmfMean μ₁ * pmfMean μ₂
    rw [hbind_val.2]
    simp_rw [hinner_val]
    change (∑' x : ℝ × ℕ × ℕ, (μ₁ x).toReal * (x.1 * pmfMean μ₂)) =
      pmfMean μ₁ * pmfMean μ₂
    simp_rw [← mul_assoc]
    rw [tsum_mul_right]; rfl
  · change pmfExp (μ₁.bind g) (fun z => z.1 ^ 2) = pmfSecondMoment μ₁ * pmfSecondMoment μ₂
    rw [hbind_sq.2]
    simp_rw [hinner_sq_val]
    change (∑' x : ℝ × ℕ × ℕ, (μ₁ x).toReal * (x.1 ^ 2 * pmfSecondMoment μ₂)) =
      pmfSecondMoment μ₁ * pmfSecondMoment μ₂
    simp_rw [← mul_assoc]
    rw [tsum_mul_right]; rfl
  · change pmfExp (μ₁.bind g) (fun z => (z.2.1 : ℝ)) =
      pmfExpQueries μ₁ + pmfExpQueries μ₂
    rw [hbind_q.2]
    simp_rw [hinner_q_val]
    have heq : (fun x : ℝ × ℕ × ℕ =>
          (μ₁ x).toReal * ((x.2.1 : ℝ) + pmfExpQueries μ₂)) =
        fun x => (μ₁ x).toReal * (x.2.1 : ℝ) + pmfExpQueries μ₂ * (μ₁ x).toReal := by
      ext x; ring
    change (∑' x : ℝ × ℕ × ℕ, (μ₁ x).toReal * ((x.2.1 : ℝ) + pmfExpQueries μ₂)) =
      pmfExpQueries μ₁ + pmfExpQueries μ₂
    rw [heq, h₁.summable_queries.tsum_add ((pmf_toReal_summable μ₁).mul_left _), tsum_mul_left,
      pmf_toReal_tsum μ₁, mul_one]; rfl
  · change pmfExp (μ₁.bind g) (fun z => (z.2.2 : ℝ)) =
      pmfExpSteps μ₁ + pmfExpSteps μ₂ + (dt : ℝ)
    rw [hbind_t.2]
    simp_rw [hinner_t_val]
    have heq : (fun x : ℝ × ℕ × ℕ =>
          (μ₁ x).toReal * ((x.2.2 : ℝ) + pmfExpSteps μ₂ + (dt : ℝ))) =
        fun x => (μ₁ x).toReal * (x.2.2 : ℝ) +
          (pmfExpSteps μ₂ + (dt : ℝ)) * (μ₁ x).toReal := by
      ext x; ring
    change (∑' x : ℝ × ℕ × ℕ,
        (μ₁ x).toReal * ((x.2.2 : ℝ) + pmfExpSteps μ₂ + (dt : ℝ))) =
      pmfExpSteps μ₁ + pmfExpSteps μ₂ + (dt : ℝ)
    rw [heq, h₁.summable_steps.tsum_add ((pmf_toReal_summable μ₁).mul_left _), tsum_mul_left,
      pmf_toReal_tsum μ₁, mul_one]
    change pmfExpSteps μ₁ + (pmfExpSteps μ₂ + (dt : ℝ)) = _; ring

/-- Independent product of a list of `CostedPMF ℝ`s. -/
@[expose] noncomputable def costProdList (dt : ℕ) : List (CostedPMF ℝ) → CostedPMF ℝ
  | [] => costPure 1
  | μ :: tl => costMul dt μ (costProdList dt tl)

lemma costPure_moments (a : ℝ) :
    HasFiniteMoments (costPure a) ∧
    pmfMean (costPure a) = a ∧
    pmfSecondMoment (costPure a) = a ^ 2 ∧
    pmfExpQueries (costPure a) = 0 ∧
    pmfExpSteps (costPure a) = 0 := by
  have h1 : ∀ f : ℝ × ℕ × ℕ → ℝ,
      Summable (fun x => (costPure a x).toReal * f x) ∧
      pmfExp (costPure a) f = f (a, 0, 0) := by
    intro f
    have hsupp : ∀ x : ℝ × ℕ × ℕ, x ≠ (a, 0, 0) → (costPure a x).toReal * f x = 0 :=
      fun x hx => by simp [costPure, PMF.pure_apply, hx]
    refine ⟨summable_of_ne_finset_zero (s := {(a, 0, 0)})
      (fun x hx => hsupp x (by simpa using hx)), ?_⟩
    unfold pmfExp
    rw [tsum_eq_single (a, 0, 0) hsupp]
    simp [costPure]
  refine ⟨⟨(h1 _).1, (h1 _).1, (h1 _).1⟩, (h1 _).2, (h1 _).2, ?_, ?_⟩ <;>
    simp [(h1 _).2, pmfExpQueries, pmfExpSteps]

lemma costProdList_moments (dt : ℕ) (L : List (CostedPMF ℝ))
    (hL : ∀ μ ∈ L, HasFiniteMoments μ) :
    HasFiniteMoments (costProdList dt L) ∧
    pmfMean (costProdList dt L) = (L.map pmfMean).prod ∧
    pmfSecondMoment (costProdList dt L) = (L.map pmfSecondMoment).prod ∧
    pmfExpQueries (costProdList dt L) = (L.map pmfExpQueries).sum ∧
    pmfExpSteps (costProdList dt L) = (L.map pmfExpSteps).sum + (L.length : ℝ) * (dt : ℝ) := by
  induction L with
  | nil =>
    have hp := costPure_moments 1
    simpa [costProdList] using hp
  | cons μ tl ih =>
    have hμ := hL μ List.mem_cons_self
    have htl := ih (fun ν hν => hL ν (List.mem_cons_of_mem μ hν))
    have hm := costMul_moments dt hμ htl.1
    refine ⟨hm.1, ?_, ?_, ?_, ?_⟩
    · simp only [costProdList, List.map_cons, List.prod_cons, hm.2.1, htl.2.1]
    · simp only [costProdList, List.map_cons, List.prod_cons, hm.2.2.1, htl.2.2.1]
    · simp only [costProdList, List.map_cons, List.sum_cons, hm.2.2.2.1, htl.2.2.2.1]
    · simp only [costProdList, List.map_cons, List.sum_cons, List.length_cons, hm.2.2.2.2,
        htl.2.2.2.2]
      push_cast; ring

end CostedPMFAPI

section IidAverages

/-! ### 3. Independent Sum / Batch Average Helper (for Theorem 1.2) -/

/-- Sum of `L` i.i.d. draws from `μ : CostedPMF ℝ`. -/
@[expose] noncomputable def costIidSum (μ : CostedPMF ℝ) : ℕ → CostedPMF ℝ
  | 0 => costPure 0
  | L + 1 =>
    costBind (costIidSum μ L) fun s =>
      costMap 1 (fun y => s + y) μ

/-- Average `L⁻¹ ∑_{j=1}^L Y_j` of `L` i.i.d. draws from `μ` (guarded by `L ≥ 1`). -/
@[expose] noncomputable def costIidAvg (μ : CostedPMF ℝ) (L : ℕ) : CostedPMF ℝ :=
  costMap 1 (fun s => s / (L : ℝ)) (costIidSum μ L)

/-- Variance and cost identities for `costIidAvg μ L` (`L ≥ 1`). -/
theorem costIidAvg_moments (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ)
    {L : ℕ} (hL : 1 ≤ L) :
    HasFiniteMoments (costIidAvg μ L) ∧
    pmfMean (costIidAvg μ L) = pmfMean μ ∧
    pmfSecondMoment (costIidAvg μ L) - (pmfMean μ) ^ 2 =
      (pmfSecondMoment μ - (pmfMean μ) ^ 2) / (L : ℝ) ∧
    pmfExpQueries (costIidAvg μ L) = (L : ℝ) * pmfExpQueries μ ∧
    pmfExpSteps (costIidAvg μ L) = (L : ℝ) * (pmfExpSteps μ + 1) + 1 := by
  have hsum : ∀ n : ℕ,
      HasFiniteMoments (costIidSum μ n) ∧
      pmfMean (costIidSum μ n) = (n : ℝ) * pmfMean μ ∧
      pmfSecondMoment (costIidSum μ n) =
        (n : ℝ) * pmfSecondMoment μ + ((n : ℝ) * ((n : ℝ) - 1)) * (pmfMean μ) ^ 2 ∧
      pmfExpQueries (costIidSum μ n) = (n : ℝ) * pmfExpQueries μ ∧
      pmfExpSteps (costIidSum μ n) = (n : ℝ) * (pmfExpSteps μ + 1) := by
    intro n
    induction n with
    | zero =>
      have hp := costPure_moments 0
      refine ⟨hp.1, ?_, ?_, ?_, ?_⟩ <;>
        simp [costIidSum, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    | succ k ih =>
      rcases ih with ⟨hfk, hmk, hsk, hqk, htk⟩
      let ν := costIidSum μ k
      let step (s y : ℝ × ℕ × ℕ) : ℝ × ℕ × ℕ :=
        (s.1 + y.1, y.2.1 + s.2.1, y.2.2 + 1 + s.2.2)
      let f : ℝ × ℕ × ℕ → CostedPMF ℝ := fun s => μ.map (step s)
      have hdef : costIidSum μ (k + 1) = ν.bind f := by
        change ν.bind (fun s => addCost s.2.1 s.2.2 (costMap 1 (fun y => s.1 + y) μ)) = ν.bind f
        congr 1; funext s
        simp only [addCost, costMap, f, step, PMF.map_comp]; rfl
      rw [hdef]
      -- Same clean bind calculation for `s + y`:
      have hsq_in : ∀ s : ℝ × ℕ × ℕ,
          Summable (fun y : ℝ × ℕ × ℕ => (μ y).toReal * (s.1 + y.1) ^ 2) := fun s => by
        have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * (s.1 + y.1) ^ 2) =
            fun y => s.1 ^ 2 * (μ y).toReal + (2 * s.1) * ((μ y).toReal * y.1) +
              (μ y).toReal * y.1 ^ 2 := by ext y; ring
        rw [this]
        exact (((pmf_toReal_summable μ).mul_left _).add
          (hfin.summable_val.mul_left _)).add hfin.summable_sq
      have hsq_val : ∀ s : ℝ × ℕ × ℕ, pmfExp (f s) (fun z => z.1 ^ 2) =
          s.1 ^ 2 + 2 * s.1 * pmfMean μ + pmfSecondMoment μ := fun s => by
        rw [(pmfExp_map_nonneg μ (step s) (f := fun z => z.1 ^ 2)
          (fun _ => sq_nonneg _) (hsq_in s)).2]
        unfold pmfMean pmfSecondMoment pmfExp
        dsimp only [Function.comp_apply, step]
        have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * (s.1 + y.1) ^ 2) =
            fun y => s.1 ^ 2 * (μ y).toReal + (2 * s.1) * ((μ y).toReal * y.1) +
              (μ y).toReal * y.1 ^ 2 := by ext y; ring
        rw [this,
          (((pmf_toReal_summable μ).mul_left _).add
            (hfin.summable_val.mul_left _)).tsum_add hfin.summable_sq,
          ((pmf_toReal_summable μ).mul_left _).tsum_add (hfin.summable_val.mul_left _),
          tsum_mul_left, tsum_mul_left, pmf_toReal_tsum μ, mul_one]
      have hsq := pmfExp_bind_nonneg ν f (h := fun z => z.1 ^ 2) (fun _ => sq_nonneg _)
        (fun s => (pmfExp_map_nonneg μ (step s) (f := fun z => z.1 ^ 2)
          (fun _ => sq_nonneg _) (hsq_in s)).1)
        (by
          simp_rw [hsq_val]
          have : (fun s => (ν s).toReal * (s.1 ^ 2 + 2 * s.1 * pmfMean μ + pmfSecondMoment μ)) =
              fun s => (ν s).toReal * s.1 ^ 2 + (2 * pmfMean μ) * ((ν s).toReal * s.1) +
                pmfSecondMoment μ * (ν s).toReal := by ext s; ring
          rw [this]
          exact (hfk.summable_sq.add (hfk.summable_val.mul_left _)).add
            ((pmf_toReal_summable ν).mul_left _))
      have habs_in : ∀ s : ℝ × ℕ × ℕ,
          Summable (fun y : ℝ × ℕ × ℕ => (μ y).toReal * |s.1 + y.1|) := fun s =>
        Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun y => by have := abs_add_le s.1 y.1; nlinarith [pmf_toReal_nonneg μ y])
          (((pmf_toReal_summable μ).mul_left |s.1|).add hfin.summable_abs)
      have hval := pmfExp_bind_of_abs ν f (h := fun z => z.1)
        (fun s => (pmfExp_map_of_abs μ (step s) (f := fun z => z.1) (habs_in s)).1)
        (Summable.of_nonneg_of_le
          (fun _ => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ => by positivity))
          (fun s => by
            rw [(pmfExp_map_nonneg μ (step s) (f := fun z => |z.1|)
              (fun _ => abs_nonneg _) (habs_in s)).2]
            have h1 : pmfExp μ (fun y => |s.1 + y.1|) ≤ |s.1| + pmfExp μ (fun y => |y.1|) := by
              calc pmfExp μ (fun y => |s.1 + y.1|)
                  = ∑' y, (μ y).toReal * |s.1 + y.1| := rfl
                _ ≤ ∑' y, (|s.1| * (μ y).toReal + (μ y).toReal * |y.1|) :=
                    (habs_in s).tsum_le_tsum (fun y => by
                      have := abs_add_le s.1 y.1; nlinarith [pmf_toReal_nonneg μ y])
                      (((pmf_toReal_summable μ).mul_left _).add hfin.summable_abs)
                _ = |s.1| * 1 + pmfExp μ (fun y => |y.1|) := by
                    rw [((pmf_toReal_summable μ).mul_left _).tsum_add hfin.summable_abs,
                      tsum_mul_left, pmf_toReal_tsum μ]; rfl
                _ = |s.1| + pmfExp μ (fun y => |y.1|) := by ring
            have h1' : pmfExp μ ((fun z : ℝ × ℕ × ℕ => |z.1|) ∘ step s) ≤
                |s.1| + pmfExp μ (fun y => |y.1|) := h1
            change (ν s).toReal * pmfExp μ ((fun z : ℝ × ℕ × ℕ => |z.1|) ∘ step s) ≤
              (ν s).toReal * |s.1| + (ν s).toReal * pmfExp μ (fun y => |y.1|)
            nlinarith [pmf_toReal_nonneg ν s])
          (hfk.summable_abs.add
            ((pmf_toReal_summable ν).mul_right (pmfExp μ (fun y => |y.1|)))))
      have hq_in : ∀ s : ℝ × ℕ × ℕ,
          Summable (fun y : ℝ × ℕ × ℕ => (μ y).toReal * ((y.2.1 + s.2.1 : ℕ) : ℝ)) :=
        fun s => by
          have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * ((y.2.1 + s.2.1 : ℕ) : ℝ)) =
              fun y => (μ y).toReal * (y.2.1 : ℝ) + (s.2.1 : ℝ) * (μ y).toReal := by
            ext y; push_cast; ring
          rw [this]; exact hfin.summable_queries.add ((pmf_toReal_summable μ).mul_left _)
      have hq_val : ∀ s : ℝ × ℕ × ℕ,
          pmfExp (f s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries μ := fun s => by
        rw [(pmfExp_map_nonneg μ (step s) (f := fun z => (z.2.1 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hq_in s)).2]
        unfold pmfExpQueries pmfExp
        dsimp only [Function.comp_apply, step]
        have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * ((y.2.1 + s.2.1 : ℕ) : ℝ)) =
            fun y => (μ y).toReal * (y.2.1 : ℝ) + (s.2.1 : ℝ) * (μ y).toReal := by
          ext y; push_cast; ring
        rw [this, hfin.summable_queries.tsum_add ((pmf_toReal_summable μ).mul_left _),
          tsum_mul_left, pmf_toReal_tsum μ, mul_one]; ring
      have hq := pmfExp_bind_nonneg ν f (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
        (fun s => (pmfExp_map_nonneg μ (step s) (f := fun z => (z.2.1 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hq_in s)).1)
        (by
          simp_rw [hq_val]
          have : (fun s => (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ)) =
              fun s => (ν s).toReal * (s.2.1 : ℝ) + pmfExpQueries μ * (ν s).toReal := by
            ext s; ring
          rw [this]; exact hfk.summable_queries.add ((pmf_toReal_summable ν).mul_left _))
      have ht_in : ∀ s : ℝ × ℕ × ℕ,
          Summable (fun y : ℝ × ℕ × ℕ =>
            (μ y).toReal * ((y.2.2 + 1 + s.2.2 : ℕ) : ℝ)) :=
        fun s => by
          have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * ((y.2.2 + 1 + s.2.2 : ℕ) : ℝ)) =
              fun y => (μ y).toReal * (y.2.2 : ℝ) + ((s.2.2 : ℝ) + 1) * (μ y).toReal := by
            ext y; push_cast; ring
          rw [this]; exact hfin.summable_steps.add ((pmf_toReal_summable μ).mul_left _)
      have ht_val : ∀ s : ℝ × ℕ × ℕ,
          pmfExp (f s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + (pmfExpSteps μ + 1) :=
        fun s => by
          rw [(pmfExp_map_nonneg μ (step s) (f := fun z => (z.2.2 : ℝ))
            (fun _ => Nat.cast_nonneg _) (ht_in s)).2]
          unfold pmfExpSteps pmfExp
          dsimp only [Function.comp_apply, step]
          have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * ((y.2.2 + 1 + s.2.2 : ℕ) : ℝ)) =
              fun y => (μ y).toReal * (y.2.2 : ℝ) + ((s.2.2 : ℝ) + 1) * (μ y).toReal := by
            ext y; push_cast; ring
          rw [this, hfin.summable_steps.tsum_add ((pmf_toReal_summable μ).mul_left _),
            tsum_mul_left, pmf_toReal_tsum μ, mul_one]; ring
      have ht := pmfExp_bind_nonneg ν f (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
        (fun s => (pmfExp_map_nonneg μ (step s) (f := fun z => (z.2.2 : ℝ))
          (fun _ => Nat.cast_nonneg _) (ht_in s)).1)
        (by
          simp_rw [ht_val]
          have : (fun s => (ν s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ + 1))) =
              fun s => (ν s).toReal * (s.2.2 : ℝ) + (pmfExpSteps μ + 1) * (ν s).toReal := by
            ext s; ring
          rw [this]; exact hfk.summable_steps.add ((pmf_toReal_summable ν).mul_left _))
      refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
      · change pmfExp (ν.bind f) (fun z => z.1) = _
        rw [hval.2]
        have hv : ∀ s : ℝ × ℕ × ℕ, pmfExp (f s) (fun z => z.1) = s.1 + pmfMean μ :=
          fun s => by
            rw [(pmfExp_map_of_abs μ (step s) (f := fun z => z.1) (habs_in s)).2]
            unfold pmfMean pmfExp
            dsimp only [Function.comp_apply, step]
            have : (fun y : ℝ × ℕ × ℕ => (μ y).toReal * (s.1 + y.1)) =
                fun y => s.1 * (μ y).toReal + (μ y).toReal * y.1 := by ext y; ring
            rw [this, ((pmf_toReal_summable μ).mul_left _).tsum_add hfin.summable_val,
              tsum_mul_left, pmf_toReal_tsum μ, mul_one]
        simp_rw [hv]
        change (∑' s, (ν s).toReal * (s.1 + pmfMean μ)) = _
        have : (fun s => (ν s).toReal * (s.1 + pmfMean μ)) =
            fun s => (ν s).toReal * s.1 + pmfMean μ * (ν s).toReal := by ext s; ring
        rw [this, hfk.summable_val.tsum_add ((pmf_toReal_summable ν).mul_left _),
          tsum_mul_left, pmf_toReal_tsum ν, mul_one]
        change pmfMean ν + pmfMean μ = _; rw [hmk]; push_cast; ring
      · change pmfExp (ν.bind f) (fun z => z.1 ^ 2) = _
        rw [hsq.2]; simp_rw [hsq_val]
        change (∑' s, (ν s).toReal * (s.1 ^ 2 + 2 * s.1 * pmfMean μ + pmfSecondMoment μ)) = _
        have : (fun s => (ν s).toReal * (s.1 ^ 2 + 2 * s.1 * pmfMean μ + pmfSecondMoment μ)) =
            fun s => (ν s).toReal * s.1 ^ 2 + (2 * pmfMean μ) * ((ν s).toReal * s.1) +
              pmfSecondMoment μ * (ν s).toReal := by ext s; ring
        rw [this,
          (hfk.summable_sq.add (hfk.summable_val.mul_left _)).tsum_add
            ((pmf_toReal_summable ν).mul_left _),
          hfk.summable_sq.tsum_add (hfk.summable_val.mul_left _), tsum_mul_left, tsum_mul_left,
          pmf_toReal_tsum ν, mul_one]
        change pmfSecondMoment ν + 2 * pmfMean μ * pmfMean ν + pmfSecondMoment μ = _
        rw [hsk, hmk]; push_cast; ring
      · change pmfExp (ν.bind f) (fun z => (z.2.1 : ℝ)) = _
        rw [hq.2]; simp_rw [hq_val]
        change (∑' s, (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ)) = _
        have : (fun s => (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ)) =
            fun s => (ν s).toReal * (s.2.1 : ℝ) + pmfExpQueries μ * (ν s).toReal := by
          ext s; ring
        rw [this, hfk.summable_queries.tsum_add ((pmf_toReal_summable ν).mul_left _),
          tsum_mul_left, pmf_toReal_tsum ν, mul_one]
        change pmfExpQueries ν + pmfExpQueries μ = _; rw [hqk]; push_cast; ring
      · change pmfExp (ν.bind f) (fun z => (z.2.2 : ℝ)) = _
        rw [ht.2]; simp_rw [ht_val]
        change (∑' s, (ν s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ + 1))) = _
        have : (fun s => (ν s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ + 1))) =
            fun s => (ν s).toReal * (s.2.2 : ℝ) + (pmfExpSteps μ + 1) * (ν s).toReal := by
          ext s; ring
        rw [this, hfk.summable_steps.tsum_add ((pmf_toReal_summable ν).mul_left _),
          tsum_mul_left, pmf_toReal_tsum ν, mul_one]
        change pmfExpSteps ν + (pmfExpSteps μ + 1) = _; rw [htk]; push_cast; ring
  obtain ⟨hfs, hms, hss, hqs, hts⟩ := hsum L
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let avgMap (s : ℝ × ℕ × ℕ) : ℝ × ℕ × ℕ := (s.1 / (L : ℝ), s.2.1, s.2.2 + 1)
  have havg : costIidAvg μ L = (costIidSum μ L).map avgMap := rfl
  rw [havg]
  have hsq := pmfExp_map_nonneg (costIidSum μ L) avgMap
    (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _) (by
      have : (fun x : ℝ × ℕ × ℕ => (costIidSum μ L x).toReal * (x.1 / (L : ℝ)) ^ 2) =
          fun x => ((L : ℝ) ^ 2)⁻¹ * ((costIidSum μ L x).toReal * x.1 ^ 2) := by ext x; ring
      rw [this]; exact hfs.summable_sq.mul_left _)
  have hval := pmfExp_map_of_abs (costIidSum μ L) avgMap
    (f := fun z => z.1) (by
      have : (fun x : ℝ × ℕ × ℕ => (costIidSum μ L x).toReal * |x.1 / (L : ℝ)|) =
          fun x => (L : ℝ)⁻¹ * ((costIidSum μ L x).toReal * |x.1|) := by
        ext x; rw [abs_div, abs_of_pos hLpos]; ring
      rw [this]; exact hfs.summable_abs.mul_left _)
  have hq := pmfExp_map_nonneg (costIidSum μ L) avgMap
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hfs.summable_queries
  have ht := pmfExp_map_nonneg (costIidSum μ L) avgMap
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) (by
      have : (fun x : ℝ × ℕ × ℕ => (costIidSum μ L x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) =
          fun x => (costIidSum μ L x).toReal * (x.2.2 : ℝ) + (costIidSum μ L x).toReal := by
        ext x; push_cast; ring
      rw [this]; exact hfs.summable_steps.add (pmf_toReal_summable _))
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
  · change pmfExp ((costIidSum μ L).map avgMap) (fun z => z.1) = pmfMean μ
    rw [hval.2]
    change (∑' x : ℝ × ℕ × ℕ, (costIidSum μ L x).toReal * (x.1 / (L : ℝ))) = pmfMean μ
    have : (fun x : ℝ × ℕ × ℕ => (costIidSum μ L x).toReal * (x.1 / (L : ℝ))) =
        fun x => (L : ℝ)⁻¹ * ((costIidSum μ L x).toReal * x.1) := by ext x; ring
    rw [this, tsum_mul_left]; change (L : ℝ)⁻¹ * pmfMean (costIidSum μ L) = _
    rw [hms]; field_simp [hLne]
  · change pmfExp ((costIidSum μ L).map avgMap) (fun z => z.1 ^ 2) - (pmfMean μ) ^ 2 = _
    rw [hsq.2]
    change (∑' x : ℝ × ℕ × ℕ, (costIidSum μ L x).toReal * (x.1 / (L : ℝ)) ^ 2) -
      (pmfMean μ) ^ 2 = _
    have : (fun x : ℝ × ℕ × ℕ => (costIidSum μ L x).toReal * (x.1 / (L : ℝ)) ^ 2) =
        fun x => ((L : ℝ) ^ 2)⁻¹ * ((costIidSum μ L x).toReal * x.1 ^ 2) := by ext x; ring
    rw [this, tsum_mul_left]
    change ((L : ℝ) ^ 2)⁻¹ * pmfSecondMoment (costIidSum μ L) - _ = _
    rw [hss]; field_simp [hLne]; ring
  · change pmfExp ((costIidSum μ L).map avgMap) (fun z => (z.2.1 : ℝ)) = _
    rw [hq.2]; exact hqs
  · change pmfExp ((costIidSum μ L).map avgMap) (fun z => (z.2.2 : ℝ)) = _
    rw [ht.2]
    change (∑' x : ℝ × ℕ × ℕ, (costIidSum μ L x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) = _
    have : (fun x : ℝ × ℕ × ℕ => (costIidSum μ L x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) =
        fun x => (costIidSum μ L x).toReal * (x.2.2 : ℝ) + (costIidSum μ L x).toReal := by
      ext x; push_cast; ring
    rw [this, hfs.summable_steps.tsum_add (pmf_toReal_summable _), pmf_toReal_tsum]
    change pmfExpSteps (costIidSum μ L) + 1 = _; rw [hts]

end IidAverages

end Papers.arxiv_2608_08616
