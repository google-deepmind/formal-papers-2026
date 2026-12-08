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

public import Papers.arxiv_2608_08616.ProposeStage

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Weighted 2-Tree Proposals (Algorithm 5 `Propose` & Lemma 17)

This module formalizes Algorithm 5 (`Propose`) and **Lemma 17** (`lem:samp-tree-law`, Eq. 39)
of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔
      T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma summable_of_finite_support' {α : Type*} {f : α → ℝ}
    (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun x hx => by
    by_contra hne
    exact hx (hf.mem_toFinset.mpr hne)

private lemma propose_queries_combine {p q1 q23 : ℝ} {D : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D)
    (hq1 : q1 ≤ 2 + 3 * ((D : ℝ) + 1) ^ 2 * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)))
    (hq23 : q23 ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (7 / 5) * p * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * 200) :
    q1 + q23 ≤ 200 := by
  obtain ⟨hpΓ, hp_lt, _, _, hbranch⟩ := lemma17_constants hp0 hD hlll
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_pos : 0 < H := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    positivity
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ0 : 0 ≤ Γ := sq_nonneg _
  have h1m2pD2 : (81 / 100 : ℝ) < 1 - 2 * p * (D : ℝ) ^ 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ Γ := by dsimp [Γ]; nlinarith
    have hle : p * (D : ℝ) ^ 2 ≤ p * Γ := mul_le_mul_of_nonneg_left hD2 hp0
    linarith [hpΓ]
  have hdiv_le : 2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2) ≤ 2 * (1 / 10.87) / (81 / 100) := by
    have h1 : 2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2) ≤
        2 * (1 / 10.87) / (1 - 2 * p * (D : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith [hpΓ]) (by linarith)
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m2pD2.le)
  have hloc_q : 2 + 13 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) ≤ 6 := by linarith
  have hrec_q : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * 200) +
      (7 / 5) * p * Γ * H * 200 ≤ (97 / 100 : ℝ) * 200 := by
    have h1 : (7 / 5) * p * Γ * H ≤ (1 + 2.4 * p) * ((7 / 5) * p * Γ * H) := by
      have : 0 ≤ 2.4 * p * ((7 / 5) * p * Γ * H) := by positivity
      linarith
    have hrew : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * 200) +
        (1 + 2.4 * p) * ((7 / 5) * p * Γ * H) * 200 =
        ((1 + 2.4 * p) *
          (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H)) * 200 := by ring
    linarith [hbranch]
  have hrew_loc : 2 + 3 * Γ * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) +
      (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (10 * Γ) =
      2 + 13 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) := by ring
  rw [mul_add] at hq23
  linarith

private lemma propose_steps_combine {p t1 t23 : ℝ} {D k : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D)
    (ht1 : t1 ≤ 2 * ((k : ℝ) + 1) +
      ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)))
    (ht23 : t23 ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
        (25 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      (24 * p) * (3 * (((D : ℝ) + 1) ^ 2) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (1 + 2.4 * p)) +
      (7 / 5) * p * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1) +
      (24 * p) * (((D : ℝ) + 1) ^ 2) ^ 2) :
    t1 + t23 ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
  obtain ⟨hpΓ, hp_lt, hH_lt, _, hbranch⟩ := lemma17_constants hp0 hD hlll
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  set T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_pos : 0 < H := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    positivity
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by dsimp [Γ]; nlinarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hTb0 : 0 ≤ T_bound := by dsimp [T_bound]; positivity
  have h1m2pD2 : (81 / 100 : ℝ) < 1 - 2 * p * (D : ℝ) ^ 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ Γ := by dsimp [Γ]; nlinarith
    have hle : p * (D : ℝ) ^ 2 ≤ p * Γ := mul_le_mul_of_nonneg_left hD2 hp0
    linarith [hpΓ]
  have hdiv_le : 2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2) ≤ 2 * (1 / 10.87) / (81 / 100) := by
    have h1 : 2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2) ≤
        2 * (1 / 10.87) / (1 - 2 * p * (D : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith [hpΓ]) (by linarith)
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m2pD2.le)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrec_t :
      (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
      (7 / 5) * p * Γ * H * (T_bound + 1) ≤ (97 / 100 : ℝ) * (T_bound + 1) := by
    have h1 : (7 / 5) * p * Γ * H ≤ (1 + 2.4 * p) * ((7 / 5) * p * Γ * H) := by
      have : 0 ≤ 2.4 * p * ((7 / 5) * p * Γ * H) := by positivity
      linarith
    have hrew : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
        (1 + 2.4 * p) * ((7 / 5) * p * Γ * H) =
        (1 + 2.4 * p) *
          (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H) := by ring
    have hcoeff : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
        (7 / 5) * p * Γ * H ≤ 97 / 100 := by linarith [hbranch]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ T_bound + 1 by positivity)
    have hfac :
        ((2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
          (7 / 5) * p * Γ * H) * (T_bound + 1) =
        (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
          (7 / 5) * p * Γ * H * (T_bound + 1) := by ring
    linarith
  have hsq_term : (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) + (24 * p) * Γ ^ 2 ≤ 12 * Γ := by
    have h1 : 72 * (p * Γ) * H * (1 + 2.4 * p) ≤
        72 * (1 / 10.87) * (9 / 8) * (1 + 2.4 * (23 / 1000)) := by
      have ha : 72 * (p * Γ) ≤ 72 * (1 / 10.87) := by linarith
      have hb : H * (1 + 2.4 * p) ≤ (9 / 8) * (1 + 2.4 * (23 / 1000)) :=
        mul_le_mul hH_lt.le (by linarith [hp_lt]) (by linarith) (by norm_num)
      have hnn : 0 ≤ H * (1 + 2.4 * p) := mul_nonneg hH_pos.le (by linarith)
      calc 72 * (p * Γ) * H * (1 + 2.4 * p) = (72 * (p * Γ)) * (H * (1 + 2.4 * p)) := by ring
        _ ≤ (72 * (1 / 10.87)) * ((9 / 8) * (1 + 2.4 * (23 / 1000))) :=
            mul_le_mul ha hb hnn (by norm_num)
        _ = _ := by ring
    have h2 : 24 * (p * Γ) ≤ 24 * (1 / 10.87) := by linarith
    have hcoeff : 72 * (p * Γ) * H * (1 + 2.4 * p) + 24 * (p * Γ) ≤ 12 := by linarith
    have heq : (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) + (24 * p) * Γ ^ 2 =
        (72 * (p * Γ) * H * (1 + 2.4 * p) + 24 * (p * Γ)) * Γ := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hcoeff hΓ0
  have hS1_small :
      2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * Γ * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) ≤
      3 * ((k : ℝ) + 1) * Γ := by
    have h1 : ((k : ℝ) + 1) * Γ * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) =
        ((k : ℝ) + 1) * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) := by ring
    rw [h1]
    have h2 : 2 + 2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2) ≤ 3 * Γ := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)
    linarith
  have h25_small : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (25 * Γ) ≤ 6 := by
    have hrew : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (25 * Γ) =
        25 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) := by ring
    rw [hrew]; linarith
  have hcomb_lin :
      3 * ((k : ℝ) + 1) * Γ + 6 + 12 * Γ + (97 / 100 : ℝ) * (T_bound + 1) ≤ T_bound := by
    have hkΓ : Γ ≤ ((k : ℝ) + 1) * Γ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 hΓ0
    have hTdef : T_bound = 1000 * ((k : ℝ) + 1) * Γ := rfl
    linarith
  rw [mul_add] at ht23
  linarith

private lemma pmf_eq_zero_of_notMem_support {α : Type*} (μ : PMF α) {a : α}
    (ha : a ∉ μ.support) : μ a = 0 := by
  rw [PMF.mem_support_iff, not_not] at ha
  exact ha

private lemma pmfProb_map {α β : Type*} (μ : PMF α) (g : α → β) (P : β → Prop) :
    pmfProb (μ.map g) P = pmfProb μ (fun x => P (g x)) := by
  classical
  unfold pmfProb
  rw [(pmfExp_map_nonneg μ g (f := fun y => if P y then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
    (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun x => by have := pmf_toReal_nonneg μ x; split_ifs <;> linarith)
      (pmf_toReal_summable μ))).2]
  unfold pmfExp
  refine tsum_congr fun x => by by_cases hx : P (g x) <;> simp [hx]

private lemma depGraph_degree_le {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype C] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D)
    [DecidableRel (Φ.depGraph 𝒞).Adj] (u : C) :
    (Φ.depGraph 𝒞).degree u ≤ D := by
  by_cases hu : u ∈ 𝒞
  · have hle : ((Φ.depGraph 𝒞).neighborFinset u).card ≤ Φ.depDeg 𝒞 u := by
      unfold CSPFormula.depDeg
      refine Finset.card_le_card fun w hw => ?_
      have hadj := ((Φ.depGraph 𝒞).mem_neighborFinset u w).mp hw
      simp only [Finset.mem_filter]
      exact ⟨hadj.2.1, hadj⟩
    exact hle.trans (hD u hu)
  · have hemp : (Φ.depGraph 𝒞).neighborFinset u = ∅ := by
      ext w; rw [SimpleGraph.mem_neighborFinset]; simp [CSPFormula.depGraph, hu]
    simp [SimpleGraph.degree, hemp]

private def optVal {α : Type*} (g : α → ℝ) : Option α → ℝ
  | none => 0
  | some x => g x

section ProposeMain

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

private lemma initialPropPMF_support_finite (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) :
    (initialPropPMF Φ 𝒟 c₀).support.Finite :=
  (Set.finite_range (initialPropOutcome Φ 𝒟 c₀)).subset fun s hs => by
    obtain ⟨ω, _, hω⟩ := (PMF.mem_support_map_iff (initialPropOutcome Φ 𝒟 c₀)
      (biasedLocalPMF Φ) s).mp hs
    exact ⟨ω, hω⟩

private lemma initialPropPMF_summ_mul (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C)
    (g : Option (Finset C) × ℕ × ℕ → ℝ) :
    Summable (fun s => (initialPropPMF Φ 𝒟 c₀ s).toReal * g s) :=
  summable_of_finite_support' ((initialPropPMF_support_finite Φ 𝒟 c₀).subset fun s hs => by
    rw [Function.mem_support] at hs; rw [PMF.mem_support_iff]
    intro h0; exact hs (by simp [h0]))

private lemma initialPropPMF_collapse (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (g : Finset C → ℝ) :
    ∑' s : Option (Finset C) × ℕ × ℕ,
      (initialPropPMF Φ 𝒟 c₀ s).toReal * optVal g s.1 =
    ∑ T ∈ Φ.twoTrees 𝒟 c₀, pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * g T := by
  classical
  have hsome_mem : ∀ s ∈ (initialPropPMF Φ 𝒟 c₀).support,
      ∀ T, s.1 = some T → T ∈ Φ.twoTrees 𝒟 c₀ := by
    intro s hs T hT
    obtain ⟨ω, _, hω⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    rw [← hω] at hT; dsimp [initialPropOutcome] at hT
    by_cases h1 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.1
    · simp only [h1, ↓reduceIte] at hT
      split_ifs at hT
      injection hT with hEq; subst hEq
      exact canonicalTree_mem_twoTrees Φ hc₀ h1
    · simp only [h1, ↓reduceIte] at hT
      cases hT
  have hpart : ∀ s : Option (Finset C) × ℕ × ℕ,
      (initialPropPMF Φ 𝒟 c₀ s).toReal * optVal g s.1 =
      ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        ((initialPropPMF Φ 𝒟 c₀ s).toReal * (if s.1 = some T then (1 : ℝ) else 0)) * g T :=
    fun s => by
      by_cases hs : s ∈ (initialPropPMF Φ 𝒟 c₀).support
      · cases h1 : s.1 with
        | none => simp [optVal]
        | some T₀ =>
          have hT₀ := hsome_mem s hs T₀ h1
          rw [Finset.sum_eq_single T₀]
          · simp [optVal]
          · intro T _ hne; simp [hne.symm]
          · intro h; exact absurd hT₀ h
      · have h0 : initialPropPMF Φ 𝒟 c₀ s = 0 := pmf_eq_zero_of_notMem_support _ hs
        simp [h0]
  simp_rw [hpart]
  rw [Summable.tsum_finsetSum (fun T _ =>
    (initialPropPMF_summ_mul Φ 𝒟 c₀ fun s => (if s.1 = some T then (1 : ℝ) else 0) * g T).congr
      fun s => (mul_assoc _ _ _).symm)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [tsum_mul_right]; congr 1
  unfold pmfProb pmfExp
  exact tsum_congr fun x => by by_cases hx : x.1 = some T <;> simp [hx]

private lemma initialPropPMF_sum_le_exp (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (f : ℕ → ℝ) (hf0 : f 0 = 0) (hfnn : ∀ m, 0 ≤ f m) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * f T.card ≤
    pmfExp (biasedLocalPMF Φ) (fun ω => f (selectedTreeSize Φ 𝒟 c₀ ω)) := by
  classical
  rw [← initialPropPMF_collapse Φ hc₀ (fun T => f T.card)]
  have hmap := pmfExp_map_nonneg (biasedLocalPMF Φ) (initialPropOutcome Φ 𝒟 c₀)
    (f := fun s => optVal (fun T => f T.card) s.1)
    (fun s => by
      cases s.1 with
      | none => exact le_rfl
      | some _ => exact hfnn _)
    Summable.of_finite
  change pmfExp (initialPropPMF Φ 𝒟 c₀) (fun s => optVal (fun T => f T.card) s.1) ≤ _
  unfold initialPropPMF
  rw [hmap.2]; unfold pmfExp
  refine Summable.of_finite.tsum_le_tsum (fun ω => ?_) Summable.of_finite
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  dsimp only [Function.comp_apply, initialPropOutcome, selectedTreeSize]
  by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.1
  · simp only [h0, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · simp only [optVal]; exact hfnn _
  · simp only [h0, ↓reduceIte, optVal, hf0, le_refl]

private lemma initialPropPMF_cancel (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
      ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b))) =
    uniformProb (treeEvent Φ 𝒟 c₀ T) := by
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL_D.p_nonneg hD hLLL_D.lll
  have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
    (canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1).2.2.1
  rw [initialPropPMF_prob_some Φ hT]
  have h1 : (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun c _ => ?_
    have hpc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    have h1p : 1 + Φ.violProb c ≠ 0 := by linarith
    field_simp [h1p]
  have h2 : (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun b hb => ?_
    have hpb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
    have h1p : 1 + Φ.violProb b ≠ 0 := by linarith
    have h1mp : 1 - Φ.violProb b ≠ 0 := by linarith [hLLL_D.violProb_le b (hR_sub hb), hp_lt]
    field_simp [h1p, h1mp]
  calc _ = uniformProb (treeEvent Φ 𝒟 c₀ T) *
        ((∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) * (∏ c ∈ T, (1 + Φ.violProb c) / 2)) *
        ((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b))) := by
        ring
    _ = uniformProb (treeEvent Φ 𝒟 c₀ T) := by rw [h1, h2, mul_one, mul_one]

private lemma initialPropPMF_reach_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
      ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹)) ≤
      (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL_D.mono hℰ)
  have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
  have hcancel := initialPropPMF_cancel Φ hLLL_D hD hT
  have hrew : pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
        ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
            (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
              treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹)) =
      uniformProb (treeEvent Φ 𝒟 c₀ T) *
        ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          ((1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
           (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))⁻¹ := by
    rw [← mul_assoc, hcancel]; congr 1
    refine Finset.prod_congr rfl fun i _ => (mul_inv _ _).symm
  rw [hrew]
  have hE_le : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ p ^ T.card := by
    have hsub : treeEvent Φ 𝒟 c₀ T ⊆ Φ.allViolSet T := Finset.inter_subset_left
    have h1 : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ uniformProb (Φ.allViolSet T) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
    rw [uniformProb_allViolSet_of_indep Φ hT'.1 hT'.2.2.2.1] at h1
    exact h1.trans (by
      calc ∏ c ∈ T, Φ.violProb c ≤ ∏ _c ∈ T, p :=
            Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
              (fun c hc => hLLL_D.violProb_le c (hT'.1 hc))
        _ = p ^ T.card := by simp)
  have hfac_ge : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      1 - 1.2 * p ≤
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S) := fun i => by
    set 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
    set dᵢ := (nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2
    have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒟 :=
      (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans (Finset.erase_subset _ _)
    have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
    have hwb := sum_treeWeight_bounds Φ (hLLL_D.mono h𝒟ᵢ_sub) hD (c₀ := dᵢ)
    have hbal := sum_odd_sub_even_treeWeight Φ hdᵢ_mem
      (fun ℰ hℰ => hpos_D ℰ (hℰ.trans h𝒟ᵢ_sub))
    have hWev0 : 0 ≤ ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
        treeWeight Φ 𝒟ᵢ dᵢ S :=
      Finset.sum_nonneg fun S hS =>
        (treeWeight_le_pow Φ (hLLL_D.mono h𝒟ᵢ_sub) hD (Finset.mem_filter.mp hS).1).1
    have hr0 : 0 ≤ Φ.marginalViolProb 𝒟ᵢ dᵢ :=
      (Φ.marginalViolProb_bounds (hLLL_D.mono h𝒟ᵢ_sub) hdᵢ_mem).1
    have hmul0 : 0 ≤ (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
        treeWeight Φ 𝒟ᵢ dᵢ S) * Φ.marginalViolProb 𝒟ᵢ dᵢ := mul_nonneg hWev0 hr0
    have hid : (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
        (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
          treeWeight Φ 𝒟ᵢ dᵢ S) =
        1 - (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card), treeWeight Φ 𝒟ᵢ dᵢ S) +
          (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) *
            Φ.marginalViolProb 𝒟ᵢ dᵢ := by linarith [hbal]
    linarith [hwb.2.1]
  have hprod_le : ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
        ((1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
         (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))⁻¹ ≤ H ^ T.card := by
    have hinv_ge1 : 1 ≤ (1 - 1.2 * p)⁻¹ := by rw [one_le_inv₀ h1m12p]; linarith
    calc _ ≤ ∏ _i : Fin (nbrTwoList Φ 𝒟 c₀ T).length, (1 - 1.2 * p)⁻¹ :=
          Finset.prod_le_prod₀
            (fun i _ => inv_nonneg.mpr (le_trans h1m12p.le (hfac_ge i)))
            (fun i _ => inv_anti₀ h1m12p (hfac_ge i))
      _ = ((1 - 1.2 * p)⁻¹) ^ (nbrTwoList Φ 𝒟 c₀ T).length := by simp
      _ ≤ ((1 - 1.2 * p)⁻¹) ^ ((D + 1) ^ 2 * T.card) :=
          pow_le_pow_right₀ hinv_ge1 (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)
      _ = H ^ T.card := by rw [pow_mul, hH_eq, inv_pow]
  calc _ ≤ p ^ T.card * H ^ T.card :=
        mul_le_mul hE_le hprod_le
          (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (le_trans h1m12p.le (hfac_ge i)))
          (pow_nonneg hp0 _)
    _ = (p * H) ^ T.card := (mul_pow _ _ _).symm

private lemma initialPropPMF_stage1_queries_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hc₀ : c₀ ∈ 𝒟) (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) :
    pmfExpQueries (initialPropPMF Φ 𝒟 c₀) ≤
      2 + 3 * ((D : ℝ) + 1) ^ 2 * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) := by
  classical
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  have hET_mom := biased_selectedTreeSize_moments Φ hc₀ hLLL_D hD
  unfold pmfExpQueries initialPropPMF
  rw [(pmfExp_map_nonneg (biasedLocalPMF Φ) (initialPropOutcome Φ 𝒟 c₀)
    (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
    Summable.of_finite).2]
  have hpw : ∀ ω : LocalSampleSpace V Q C,
      (((initialPropOutcome Φ 𝒟 c₀ ω).2.1 : ℕ) : ℝ) ≤
      2 + 3 * Γ * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ) := fun ω => by
    dsimp only [initialPropOutcome, selectedTreeSize]
    by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.1
    · simp only [h0, ↓reduceIte]
      set T := canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)
      have hTmem := canonicalTree_mem_twoTrees Φ hc₀ h0
      have hspec := canonicalTreeState_spec Φ hc₀ h0
      have hdegG : ∀ u : C, (Φ.depGraph 𝒟).degree u ≤ D :=
        depGraph_degree_le Φ hLLL_D.depDeg_le
      have hR_le :
          (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card ≤ D ^ 2 * T.card := by
        have hsub : canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1) ⊆
            T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒟)).neighborFinset u) := by
          intro b hb
          rcases hspec.2.2.2.2.2.2.2.2.1 b hb with ⟨u, hu, hadj⟩
          exact Finset.mem_biUnion.mpr
            ⟨u, hu, ((sqGraph (Φ.depGraph 𝒟)).mem_neighborFinset u b).mpr hadj.symm⟩
        calc (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card
            ≤ (T.biUnion (fun u => (sqGraph (Φ.depGraph 𝒟)).neighborFinset u)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ u ∈ T, ((sqGraph (Φ.depGraph 𝒟)).neighborFinset u).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ T, D ^ 2 := Finset.sum_le_sum fun u _ => sqGraph_degree_le _ hdegG u
          _ = D ^ 2 * T.card := by simp [mul_comm]
      have hF_le : (freeOne Φ 𝒟 c₀ T).card ≤ (D - 1) * T.card + 1 :=
        card_freeOne_le Φ hD hLLL_D.depDeg_le hTmem
      have hnat : 2 * (T.card + (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card) +
          (freeOne Φ 𝒟 c₀ T).card ≤ 2 + 3 * (D + 1) ^ 2 * T.card := by
        have h1 : (D - 1) * T.card ≤ D * T.card := Nat.mul_le_mul_right _ (Nat.sub_le D 1)
        have hexp : 2 + 3 * (D + 1) ^ 2 * T.card =
            2 + (3 * D ^ 2 + 6 * D + 3) * T.card := by ring
        have hexpL : 2 * (T.card + D ^ 2 * T.card) + (D * T.card + 1) =
            1 + (2 * D ^ 2 + D + 2) * T.card := by ring
        have hcoeff : 2 * D ^ 2 + D + 2 ≤ 3 * D ^ 2 + 6 * D + 3 := by omega
        have hmul := Nat.mul_le_mul_right T.card hcoeff
        omega
      have hcast : ((2 * (T.card + (canonicalRejected Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card)
          + (freeOne Φ 𝒟 c₀ T).card : ℕ) : ℝ) ≤ 2 + 3 * Γ * (T.card : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hnat; simpa [Γ] using this
      split_ifs <;> exact hcast
    · simp [h0]
  unfold pmfExp; simp only [Function.comp_apply]
  calc _ ≤ ∑' ω, (biasedLocalPMF Φ ω).toReal *
          (2 + 3 * Γ * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
        Summable.of_finite.tsum_le_tsum
          (fun ω => mul_le_mul_of_nonneg_left (hpw ω) ENNReal.toReal_nonneg)
          Summable.of_finite
    _ = 2 + 3 * Γ * pmfExp (biasedLocalPMF Φ)
          (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
        have heq : (fun ω => (biasedLocalPMF Φ ω).toReal *
            (2 + 3 * Γ * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ))) =
            fun ω => 2 * (biasedLocalPMF Φ ω).toReal +
              (3 * Γ) * ((biasedLocalPMF Φ ω).toReal * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
          ext ω; ring
        rw [heq, Summable.of_finite.tsum_add Summable.of_finite,
          tsum_mul_left, tsum_mul_left, pmf_toReal_tsum, mul_one]; rfl
    _ ≤ 2 + 3 * Γ * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hET_mom.1
            (show 0 ≤ 3 * Γ from mul_nonneg (by norm_num) (sq_nonneg _)))

private lemma initialPropPMF_stage1_steps_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hkD : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k) :
    pmfExpSteps (initialPropPMF Φ 𝒟 c₀) ≤
      2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 *
        (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) := by
  classical
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  have hET_mom := biased_selectedTreeSize_moments Φ hc₀ hLLL_D hD
  have hmaxW : Φ.maxWidth 𝒟 ≤ k := Finset.sup_le hkD
  have hmaxD : Φ.maxDepDeg 𝒟 ≤ D := Finset.sup_le fun c hcC => hLLL_D.depDeg_le c hcC
  unfold pmfExpSteps initialPropPMF
  rw [(pmfExp_map_nonneg (biasedLocalPMF Φ) (initialPropOutcome Φ 𝒟 c₀)
    (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
    Summable.of_finite).2]
  have hpw : ∀ ω : LocalSampleSpace V Q C,
      (((initialPropOutcome Φ 𝒟 c₀ ω).2.2 : ℕ) : ℝ) ≤
      2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * Γ * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ) := fun ω => by
    dsimp only [initialPropOutcome, selectedTreeSize]
    by_cases h0 : c₀ ∈ violSetOfLocal Φ 𝒟 ω.1
    · simp only [h0, ↓reduceIte]
      have hnat : (Φ.maxWidth 𝒟 + 1) *
          ((Φ.maxDepDeg 𝒟 + 1) ^ 2 *
            (canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card + 2) ≤
          2 * (k + 1) + (k + 1) * (D + 1) ^ 2 *
            (canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card := by
        set m := (canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card
        have h1 : Φ.maxWidth 𝒟 + 1 ≤ k + 1 := Nat.add_le_add_right hmaxW 1
        have h2 : (Φ.maxDepDeg 𝒟 + 1) ^ 2 ≤ (D + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hmaxD 1) 2
        have h3 : (Φ.maxDepDeg 𝒟 + 1) ^ 2 * m + 2 ≤ (D + 1) ^ 2 * m + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right m h2) 2
        calc (Φ.maxWidth 𝒟 + 1) * ((Φ.maxDepDeg 𝒟 + 1) ^ 2 * m + 2)
            ≤ (k + 1) * ((D + 1) ^ 2 * m + 2) := Nat.mul_le_mul h1 h3
          _ = 2 * (k + 1) + (k + 1) * (D + 1) ^ 2 * m := by ring
      have hcast : (((Φ.maxWidth 𝒟 + 1) *
          ((Φ.maxDepDeg 𝒟 + 1) ^ 2 *
            (canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card + 2) : ℕ) : ℝ) ≤
          2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * Γ *
            ((canonicalTree Φ 𝒟 c₀ (violSetOfLocal Φ 𝒟 ω.1)).card : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hnat; simpa [Γ] using this
      split_ifs <;> exact hcast
    · simp only [h0, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold pmfExp; simp only [Function.comp_apply]
  calc _ ≤ ∑' ω, (biasedLocalPMF Φ ω).toReal *
          (2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * Γ * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) :=
        Summable.of_finite.tsum_le_tsum
          (fun ω => mul_le_mul_of_nonneg_left (hpw ω) ENNReal.toReal_nonneg)
          Summable.of_finite
    _ = 2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * Γ *
          pmfExp (biasedLocalPMF Φ) (fun ω => (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
        have heq : (fun ω => (biasedLocalPMF Φ ω).toReal *
            (2 * ((k : ℝ) + 1) + ((k : ℝ) + 1) * Γ * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ))) =
            fun ω => (2 * ((k : ℝ) + 1)) * (biasedLocalPMF Φ ω).toReal +
              (((k : ℝ) + 1) * Γ) *
                ((biasedLocalPMF Φ ω).toReal * (selectedTreeSize Φ 𝒟 c₀ ω : ℝ)) := by
          ext ω; ring
        rw [heq, Summable.of_finite.tsum_add Summable.of_finite,
          tsum_mul_left, tsum_mul_left, pmf_toReal_tsum, mul_one]; rfl
    _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hET_mom.1
          (show 0 ≤ ((k : ℝ) + 1) * Γ from mul_nonneg (by positivity) (sq_nonneg _)))

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] [LinearOrder C] in
private lemma sum_card_sq_mul_pow_le [Finite C] (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      ((T.card : ℝ) ^ 2) * (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card ≤ 24 * p := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  change H < 9 / 8 at hH_lt
  change Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 at hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hsq_half : ∀ N : ℕ,
      ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) ≤ 12 := by
    suffices hclosed : ∀ N : ℕ,
        ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) =
        12 - (2 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 12) * (1 / 2 : ℝ) ^ N by
      intro N; rw [hclosed N]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    intro N; induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      push_cast; rw [pow_succ]; ring
  have hfiber : ∑ T ∈ Φ.twoTrees 𝒟 c₀, ((T.card : ℝ) ^ 2) * (p * H) ^ T.card =
      ∑ t ∈ Finset.Icc 1 𝒟.card,
        (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
          ((t : ℝ) ^ 2 * (p * H) ^ t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒟.card)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
        Finset.sum_const, nsmul_eq_mul]
    · intro T hT
      have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
      exact Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩, Finset.card_le_card hT'.1⟩
  rw [hfiber]
  calc _ ≤ p * H * ∑ t ∈ Finset.Icc 1 𝒟.card, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have h1 := mul_le_mul_of_nonneg_right
          (card_twoTrees_size_le_exp Φ hLLL_D.depDeg_le c₀ ht1)
          (mul_nonneg (sq_nonneg (t : ℝ)) (pow_nonneg (mul_nonneg hp0 hH_pos.le) t))
        refine h1.trans ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        simp only [Nat.add_sub_cancel]
        have heq : (Real.exp 1 * (D : ℝ) ^ 2) ^ m *
              (((m + 1 : ℕ) : ℝ) ^ 2 * (p * H) ^ (m + 1)) =
            p * H * (((m + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * p * (D : ℝ) ^ 2 * H) ^ m) := by
          rw [pow_succ', mul_pow]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) m) (sq_nonneg _))
          (mul_nonneg hp0 hH_pos.le)
    _ ≤ p * H * 12 := mul_le_mul_of_nonneg_left (hsq_half 𝒟.card) (mul_nonneg hp0 hH_pos.le)
    _ ≤ 24 * p := by
        have := mul_le_mul_of_nonneg_left hH_lt.le hp0
        linarith

private lemma costBind_initialPropPMF_prob (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (K : Option (Finset C) → CostedPMF (Option (Finset C)))
    (hK_none : K none = costPure none) (T' : Finset C) :
    pmfProb (costBind (initialPropPMF Φ 𝒟 c₀) K) (fun s => s.1 = some T') =
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
        pmfProb (K (some T)) (fun s => s.1 = some T') := by
  classical
  let f_bind : Option (Finset C) × ℕ × ℕ → CostedPMF (Option (Finset C)) :=
    fun s => addCost s.2.1 s.2.2 (K s.1)
  have hbound : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z : Option (Finset C) × ℕ × ℕ =>
        (f_bind s z).toReal * (if z.1 = some T' then (1 : ℝ) else 0)) := fun s =>
    Summable.of_nonneg_of_le
      (fun z => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun z => by
        have hnn : 0 ≤ (f_bind s z).toReal := ENNReal.toReal_nonneg
        split_ifs <;> linarith)
      (pmf_toReal_summable (f_bind s))
  have hp_out := pmfExp_bind_nonneg (initialPropPMF Φ 𝒟 c₀) f_bind
    (h := fun z => if z.1 = some T' then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num) hbound (initialPropPMF_summ_mul Φ 𝒟 c₀ _)
  have hprob_eq : pmfProb (costBind (initialPropPMF Φ 𝒟 c₀) K) (fun s => s.1 = some T') =
      pmfExp ((initialPropPMF Φ 𝒟 c₀).bind f_bind)
        (fun z => if z.1 = some T' then (1 : ℝ) else 0) := by
    unfold pmfProb costBind pmfExp
    exact tsum_congr fun z => by dsimp only [f_bind]; by_cases hz : z.1 = some T' <;> simp [hz]
  have hin : ∀ s : Option (Finset C) × ℕ × ℕ,
      pmfExp (f_bind s) (fun z => if z.1 = some T' then (1 : ℝ) else 0) =
      optVal (fun T => pmfProb (K (some T)) (fun z => z.1 = some T')) s.1 := fun s => by
    have h1 : pmfExp (f_bind s) (fun z => if z.1 = some T' then (1 : ℝ) else 0) =
        pmfProb (addCost s.2.1 s.2.2 (K s.1)) (fun z => z.1 = some T') := by
      unfold pmfProb pmfExp
      exact tsum_congr fun z => by dsimp only [f_bind]; by_cases hz : z.1 = some T' <;> simp [hz]
    rw [h1]; unfold addCost; rw [pmfProb_map]
    cases s.1 with
    | none =>
      rw [hK_none]; unfold costPure pmfProb pmfExp optVal
      rw [tsum_eq_single (none, 0, 0)]
      · simp
      · intro x hx; simp [PMF.pure_apply, hx]
    | some T => rfl
  rw [hprob_eq, hp_out.2]
  simp_rw [hin]
  unfold pmfExp
  exact initialPropPMF_collapse Φ hc₀ _

private lemma costBind_initialPropPMF_queries (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (K : Option (Finset C) → CostedPMF (Option (Finset C)))
    (hK_none : K none = costPure none)
    (hK_summ : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (K s.1 z).toReal * (z.2.1 : ℝ))) :
    Summable (fun z => (costBind (initialPropPMF Φ 𝒟 c₀) K z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (costBind (initialPropPMF Φ 𝒟 c₀) K) =
      pmfExpQueries (initialPropPMF Φ 𝒟 c₀) +
        ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
            pmfExpQueries (K (some T)) := by
  classical
  let f_bind : Option (Finset C) × ℕ × ℕ → CostedPMF (Option (Finset C)) :=
    fun s => addCost s.2.1 s.2.2 (K s.1)
  have hq_in : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (f_bind s z).toReal * (z.2.1 : ℝ)) ∧
      pmfExp (f_bind s) (fun z => (z.2.1 : ℝ)) =
        (s.2.1 : ℝ) + pmfExpQueries (K s.1) := fun s => by
    have hrew : (fun z : Option (Finset C) × ℕ × ℕ =>
        (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
        fun z => (K s.1 z).toReal * (z.2.1 : ℝ) + (s.2.1 : ℝ) * (K s.1 z).toReal := by
      ext z; push_cast; ring
    have hin : Summable (fun z : Option (Finset C) × ℕ × ℕ =>
        (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) := by
      rw [hrew]; exact (hK_summ s).add ((pmf_toReal_summable (K s.1)).mul_left _)
    have hm := pmfExp_map_nonneg (K s.1) (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2))
      (f := fun z : Option (Finset C) × ℕ × ℕ => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) hin
    refine ⟨hm.1, ?_⟩
    change pmfExp ((K s.1).map (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2)))
      (fun z => (z.2.1 : ℝ)) = _
    rw [hm.2]; unfold pmfExpQueries pmfExp; simp only [Function.comp_apply]
    rw [hrew, (hK_summ s).tsum_add ((pmf_toReal_summable (K s.1)).mul_left _),
      tsum_mul_left, pmf_toReal_tsum, mul_one]; ring
  have hq_out := pmfExp_bind_nonneg (initialPropPMF Φ 𝒟 c₀) f_bind
    (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (hq_in s).1) (initialPropPMF_summ_mul Φ 𝒟 c₀ _)
  refine ⟨hq_out.1, ?_⟩
  unfold pmfExpQueries costBind
  change pmfExp ((initialPropPMF Φ 𝒟 c₀).bind f_bind) (fun z => (z.2.1 : ℝ)) = _
  rw [hq_out.2]
  simp_rw [(hq_in _).2]
  unfold pmfExp
  have hq0 : pmfExpQueries (K none) = 0 := by
    rw [hK_none]; unfold pmfExpQueries pmfExp costPure
    rw [tsum_eq_single (none, 0, 0)]
    · simp
    · intro x hx; simp [PMF.pure_apply, hx]
  have hsplit : (fun s : Option (Finset C) × ℕ × ℕ =>
      (initialPropPMF Φ 𝒟 c₀ s).toReal * ((s.2.1 : ℝ) + pmfExpQueries (K s.1))) =
      fun s => (initialPropPMF Φ 𝒟 c₀ s).toReal * (s.2.1 : ℝ) +
        (initialPropPMF Φ 𝒟 c₀ s).toReal * optVal (fun T => pmfExpQueries (K (some T))) s.1 := by
    ext s; cases s.1 with
    | none => simp [hq0, optVal]
    | some T => simp only [optVal]; ring
  rw [hsplit, (initialPropPMF_summ_mul Φ 𝒟 c₀ _).tsum_add (initialPropPMF_summ_mul Φ 𝒟 c₀ _),
    initialPropPMF_collapse Φ hc₀]
  rfl

private lemma costBind_initialPropPMF_steps (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) (K : Option (Finset C) → CostedPMF (Option (Finset C)))
    (hK_none : K none = costPure none)
    (hK_summ : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (K s.1 z).toReal * (z.2.2 : ℝ))) :
    Summable (fun z => (costBind (initialPropPMF Φ 𝒟 c₀) K z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (costBind (initialPropPMF Φ 𝒟 c₀) K) =
      pmfExpSteps (initialPropPMF Φ 𝒟 c₀) +
        ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
            pmfExpSteps (K (some T)) := by
  classical
  let f_bind : Option (Finset C) × ℕ × ℕ → CostedPMF (Option (Finset C)) :=
    fun s => addCost s.2.1 s.2.2 (K s.1)
  have ht_in : ∀ s : Option (Finset C) × ℕ × ℕ,
      Summable (fun z => (f_bind s z).toReal * (z.2.2 : ℝ)) ∧
      pmfExp (f_bind s) (fun z => (z.2.2 : ℝ)) =
        (s.2.2 : ℝ) + pmfExpSteps (K s.1) := fun s => by
    have hrew : (fun z : Option (Finset C) × ℕ × ℕ =>
        (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
        fun z => (K s.1 z).toReal * (z.2.2 : ℝ) + (s.2.2 : ℝ) * (K s.1 z).toReal := by
      ext z; push_cast; ring
    have hin : Summable (fun z : Option (Finset C) × ℕ × ℕ =>
        (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) := by
      rw [hrew]; exact (hK_summ s).add ((pmf_toReal_summable (K s.1)).mul_left _)
    have hm := pmfExp_map_nonneg (K s.1) (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2))
      (f := fun z : Option (Finset C) × ℕ × ℕ => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) hin
    refine ⟨hm.1, ?_⟩
    change pmfExp ((K s.1).map (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2)))
      (fun z => (z.2.2 : ℝ)) = _
    rw [hm.2]; unfold pmfExpSteps pmfExp; simp only [Function.comp_apply]
    rw [hrew, (hK_summ s).tsum_add ((pmf_toReal_summable (K s.1)).mul_left _),
      tsum_mul_left, pmf_toReal_tsum, mul_one]; ring
  have ht_out := pmfExp_bind_nonneg (initialPropPMF Φ 𝒟 c₀) f_bind
    (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (ht_in s).1) (initialPropPMF_summ_mul Φ 𝒟 c₀ _)
  refine ⟨ht_out.1, ?_⟩
  unfold pmfExpSteps costBind
  change pmfExp ((initialPropPMF Φ 𝒟 c₀).bind f_bind) (fun z => (z.2.2 : ℝ)) = _
  rw [ht_out.2]
  simp_rw [(ht_in _).2]
  unfold pmfExp
  have ht0 : pmfExpSteps (K none) = 0 := by
    rw [hK_none]; unfold pmfExpSteps pmfExp costPure
    rw [tsum_eq_single (none, 0, 0)]
    · simp
    · intro x hx; simp [PMF.pure_apply, hx]
  have hsplit : (fun s : Option (Finset C) × ℕ × ℕ =>
      (initialPropPMF Φ 𝒟 c₀ s).toReal * ((s.2.2 : ℝ) + pmfExpSteps (K s.1))) =
      fun s => (initialPropPMF Φ 𝒟 c₀ s).toReal * (s.2.2 : ℝ) +
        (initialPropPMF Φ 𝒟 c₀ s).toReal * optVal (fun T => pmfExpSteps (K (some T))) s.1 := by
    ext s; cases s.1 with
    | none => simp [ht0, optVal]
    | some T => simp only [optVal]; ring
  rw [hsplit, (initialPropPMF_summ_mul Φ 𝒟 c₀ _).tsum_add (initialPropPMF_summ_mul Φ 𝒟 c₀ _),
    initialPropPMF_collapse Φ hc₀]
  rfl

private lemma stage23_queries_term_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p qT : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hq : qT ≤ (T.card : ℝ) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * 200) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * qT ≤
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card *
        (((D : ℝ) + 1) ^ 2 * (T.card : ℝ)) * 200 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_pos : 0 < H := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    positivity
  have h1 := mul_le_mul_of_nonneg_left hq
    (pmfProb_nonneg (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T))
  have hlen_le : ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) ≤ Γ * (T.card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)
    simpa [Γ] using this
  have hr_le := initialPropPMF_reach_le Φ hLLL_D hD hT
  change _ ≤ (p * H) ^ T.card at hr_le
  have hterm2 := mul_le_mul_of_nonneg_right
    (mul_le_mul hr_le hlen_le (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (show (0 : ℝ) ≤ 200 by norm_num)
  have hfac : pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
        ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
            (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
              treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * 200) =
      (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
        ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
            (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
              treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹))) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * 200 := by ring
  rw [mul_add, hfac] at h1
  linarith [h1, hterm2, mul_assoc
    (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T)) (T.card : ℝ)
    (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200)]

private lemma stage23_steps_term_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p tT : ℝ} {D k : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (ht : tT ≤ (T.card : ℝ) *
        (25 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
              ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)) +
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) *
        (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2 * (T.card : ℝ) + 1)) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * tT ≤
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) *
        (25 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * ((T.card : ℝ) ^ 2) *
        (3 * (((D : ℝ) + 1) ^ 2) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p)) +
      (T.card : ℝ) * (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card *
        (((D : ℝ) + 1) ^ 2 * (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      ((T.card : ℝ) ^ 2) * (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card *
        (((D : ℝ) + 1) ^ 2) ^ 2 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  set T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
  have hH_pos : 0 < H := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    positivity
  have hΓ0 : 0 ≤ Γ := sq_nonneg _
  have hTb0 : 0 ≤ T_bound := by dsimp [T_bound]; positivity
  have h1 := mul_le_mul_of_nonneg_left ht
    (pmfProb_nonneg (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T))
  have hlen_le : ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) ≤ Γ * (T.card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)
    simpa [Γ] using this
  have hr_le := initialPropPMF_reach_le Φ hLLL_D hD hT
  change _ ≤ (p * H) ^ T.card at hr_le
  have hterm2 := mul_le_mul_of_nonneg_right
    (mul_le_mul hr_le hlen_le (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (show (0 : ℝ) ≤ T_bound + Γ * (T.card : ℝ) + 1 by positivity)
  have hfac : pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
        ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
            (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
              treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) *
          (T_bound + Γ * (T.card : ℝ) + 1)) =
      (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
        ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
            (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
              treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹))) *
        ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * (T_bound + Γ * (T.card : ℝ) + 1) := by ring
  have hexp1 : pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
      ((T.card : ℝ) *
        (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) =
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) *
        (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * ((T.card : ℝ) ^ 2) *
        (3 * Γ ^ 2 * H * (1 + 2.4 * p)) := by ring
  have hexp2 :
      (p * H) ^ T.card * (Γ * (T.card : ℝ)) * (T_bound + Γ * (T.card : ℝ) + 1) =
      (T.card : ℝ) * (p * H) ^ T.card * (Γ * (T_bound + 1)) +
      ((T.card : ℝ) ^ 2) * (p * H) ^ T.card * Γ ^ 2 := by ring
  rw [mul_add, hexp1, hfac] at h1
  rw [hexp2] at hterm2
  linarith

/-- **Algorithm 5 (`Propose`)**: recursively proposes a $2$-tree
$T \in \mathfrak{T}_{\mathcal{C}, c_0}$ with exact probability $w_T$, or `none` with the
remaining probability $1 - \sum_T w_T$. -/
@[expose] noncomputable def proposePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    CostedPMF (Option (Finset C)) :=
  if c₀ ∈ 𝒞 then
    costBind (initialPropPMF Φ 𝒞 c₀) fun opt =>
      match opt with
      | none => costPure none
      | some T =>
        if hT : T ∈ Φ.twoTrees 𝒞 c₀ then
          proposeStage23PMF Φ 𝒞 c₀ T fun i =>
            proposePMF Φ (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2)
        else
          costPure none
  else
    costPure none
termination_by 𝒞.card
decreasing_by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  exact nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 (i.1 + 1)

theorem proposePMF_correctness_and_efficiency (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟,
      (∀ T : Finset C,
        pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = some T) =
          if T ∈ Φ.twoTrees 𝒟 c₀ then treeWeight Φ 𝒟 c₀ T else 0) ∧
      Summable (fun z => (proposePMF Φ 𝒟 c₀ z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (proposePMF Φ 𝒟 c₀) ≤ 200 ∧
      Summable (fun z => (proposePMF Φ 𝒟 c₀ z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (proposePMF Φ 𝒟 c₀) ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
  classical
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      (∀ T : Finset C,
        pmfProb (proposePMF Φ 𝒟 c₀) (fun s => s.1 = some T) =
          if T ∈ Φ.twoTrees 𝒟 c₀ then treeWeight Φ 𝒟 c₀ T else 0) ∧
      Summable (fun z => (proposePMF Φ 𝒟 c₀ z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (proposePMF Φ 𝒟 c₀) ≤ 200 ∧
      Summable (fun z => (proposePMF Φ 𝒟 c₀ z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (proposePMF Φ 𝒟 c₀) ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 by
    intro 𝒟 h𝒟 c₀ hc₀; exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    let T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ
    have hp0 : 0 ≤ p := hLLL.p_nonneg
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
    have h1m12p : 0 < 1 - 1.2 * p := by linarith [hp_lt]
    have hH_pos : 0 < H := by
      dsimp [H]
      rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      positivity
    have hΓ0 : 0 ≤ Γ := sq_nonneg _
    have hTb0 : 0 ≤ T_bound := by dsimp [T_bound]; positivity
    let K : Option (Finset C) → CostedPMF (Option (Finset C)) := fun opt =>
      match opt with
      | none => costPure none
      | some T =>
        if hT : T ∈ Φ.twoTrees 𝒟 c₀ then
          proposeStage23PMF Φ 𝒟 c₀ T fun i =>
            proposePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        else costPure none
    have hdef : proposePMF Φ 𝒟 c₀ = costBind (initialPropPMF Φ 𝒟 c₀) K := by
      rw [proposePMF]; simp only [hc₀, ↓reduceIte]; rfl
    have hKT : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
        (∀ T' : Finset C,
          pmfProb (K (some T)) (fun s => s.1 = some T') =
          if T' = T then
            (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
            (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
            (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
              (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹)
          else 0) ∧
        Summable (fun z => (K (some T) z).toReal * (z.2.1 : ℝ)) ∧
        pmfExpQueries (K (some T)) ≤
          (T.card : ℝ) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
          (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
            (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
            ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
            (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
              (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
              (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                  ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
                treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                  ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) * 200 ∧
        Summable (fun z => (K (some T) z).toReal * (z.2.2 : ℝ)) ∧
        pmfExpSteps (K (some T)) ≤
          (T.card : ℝ) *
            (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1)) +
          (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
            (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
            ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
            (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
              (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
              (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                  ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
                treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                  ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹) *
            (T_bound + Γ * (T.card : ℝ) + 1) := by
      intro T hT
      have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
      have hK_eq : K (some T) = proposeStage23PMF Φ 𝒟 c₀ T fun i =>
          proposePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) := by
        simp only [K, hT, ↓reduceDIte]
      rw [hK_eq]
      exact proposeStage23_spec Φ hLLL_D hD hT _ fun i => by
        have h𝒟ᵢ_sub : nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1) ⊆ 𝒟 :=
          (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans (Finset.erase_subset _ _)
        have h𝒟ᵢ_lt : (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)).card < n := by
          rw [← hcard]; exact nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 (i.1 + 1)
        exact ih _ h𝒟ᵢ_lt _ (h𝒟ᵢ_sub.trans h𝒟) rfl _ (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i)
    have hK_summ : ∀ s : Option (Finset C) × ℕ × ℕ,
        Summable (fun z => (K s.1 z).toReal * (z.2.1 : ℝ)) ∧
        Summable (fun z => (K s.1 z).toReal * (z.2.2 : ℝ)) := fun s => by
      cases hopt : s.1 with
      | none =>
        refine ⟨summable_of_ne_finset_zero (s := {(none, 0, 0)}) fun x hx => by
            simp [K, costPure, PMF.pure_apply, show x ≠ (none, 0, 0) by simpa using hx],
          summable_of_ne_finset_zero (s := {(none, 0, 0)}) fun x hx => by
            simp [K, costPure, PMF.pure_apply, show x ≠ (none, 0, 0) by simpa using hx]⟩
      | some T =>
        by_cases hT : T ∈ Φ.twoTrees 𝒟 c₀
        · exact ⟨(hKT T hT).2.1, (hKT T hT).2.2.2.1⟩
        · refine ⟨summable_of_ne_finset_zero (s := {(none, 0, 0)}) fun x hx => by
              simp [K, hT, costPure, PMF.pure_apply, show x ≠ (none, 0, 0) by simpa using hx],
            summable_of_ne_finset_zero (s := {(none, 0, 0)}) fun x hx => by
              simp [K, hT, costPure, PMF.pure_apply, show x ≠ (none, 0, 0) by simpa using hx]⟩
    have hbind_p := costBind_initialPropPMF_prob Φ hc₀ K rfl
    have hbind_q := costBind_initialPropPMF_queries Φ hc₀ K rfl (fun s => (hK_summ s).1)
    have hbind_t := costBind_initialPropPMF_steps Φ hc₀ K rfl (fun s => (hK_summ s).2)
    have hET_mom := biased_selectedTreeSize_moments Φ hc₀ hLLL_D hD
    rw [hdef]
    refine ⟨?_, hbind_q.1, ?_, hbind_t.1, ?_⟩
    · -- 1. Exact proposal law Eq. (39)
      intro T'
      rw [hbind_p T']
      by_cases hT' : T' ∈ Φ.twoTrees 𝒟 c₀
      · simp only [hT', ↓reduceIte]
        rw [Finset.sum_eq_single T']
        · rw [(hKT T' hT').1 T']; simp only [↓reduceIte]
          rw [← mul_assoc, initialPropPMF_cancel Φ hLLL_D hD hT']; rfl
        · intro T hT hne; rw [(hKT T hT).1 T']; simp only [Ne.symm hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd hT' h
      · simp only [hT', ↓reduceIte]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hne : T' ≠ T := fun hEq => hT' (hEq ▸ hT)
        rw [(hKT T hT).1 T']; simp only [hne, ↓reduceIte, mul_zero]
    · -- 2. Expected queries `≤ 200`
      rw [hbind_q.2]
      have hS1_q := initialPropPMF_stage1_queries_le Φ hc₀ hLLL_D hD
      have hS23_q : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * pmfExpQueries (K (some T)) ≤
          (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
          (7 / 5) * p * Γ * H * 200 := by
        calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
              (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) *
                  (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
                (p * H) ^ T.card * (Γ * (T.card : ℝ)) * 200) :=
              Finset.sum_le_sum fun T hT =>
                stage23_queries_term_le Φ hLLL_D hD hT (hKT T hT).2.2.1
          _ = (∑ T ∈ Φ.twoTrees 𝒟 c₀,
                pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ)) *
                (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
              (Γ * 200) * ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
              rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun T _ => by ring
          _ ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
              (Γ * 200) * ((7 / 5) * p * H) :=
              add_le_add
                (mul_le_mul_of_nonneg_right
                  ((initialPropPMF_sum_le_exp Φ hc₀ (fun m => (m : ℝ)) Nat.cast_zero
                    Nat.cast_nonneg).trans hET_mom.1)
                  (by positivity))
                (mul_le_mul_of_nonneg_left (sum_card_mul_pow_le Φ hLLL_D hD) (by positivity))
          _ = _ := by ring
      exact propose_queries_combine hp0 hD hLLL.lll hS1_q hS23_q
    · -- 3. Expected steps `≤ 1000 * (k + 1) * (D + 1)^2`
      rw [hbind_t.2]
      have hS1_t := initialPropPMF_stage1_steps_le Φ hc₀ hLLL_D hD fun c hcD => hk c (h𝒟 hcD)
      have hS23_t : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * pmfExpSteps (K (some T)) ≤
          (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
            (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
          (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
          (7 / 5) * p * Γ * H * (T_bound + 1) + (24 * p) * Γ ^ 2 := by
        calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
              (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ) *
                  (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
               pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * ((T.card : ℝ) ^ 2) *
                  (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
               (T.card : ℝ) * (p * H) ^ T.card * (Γ * (T_bound + 1)) +
               ((T.card : ℝ) ^ 2) * (p * H) ^ T.card * Γ ^ 2) :=
              Finset.sum_le_sum fun T hT =>
                stage23_steps_term_le Φ hLLL_D hD hT (hKT T hT).2.2.2.2
          _ = (∑ T ∈ Φ.twoTrees 𝒟 c₀,
                pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * (T.card : ℝ)) *
                (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
              (∑ T ∈ Φ.twoTrees 𝒟 c₀,
                pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.1 = some T) * ((T.card : ℝ) ^ 2)) *
                (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
              (∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * (p * H) ^ T.card) * (Γ * (T_bound + 1)) +
              (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((T.card : ℝ) ^ 2) * (p * H) ^ T.card) * Γ ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_mul]
          _ ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
                (25 * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
              (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
              ((7 / 5) * p * H) * (Γ * (T_bound + 1)) + (24 * p) * Γ ^ 2 := by
              refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
              · exact mul_le_mul_of_nonneg_right
                  ((initialPropPMF_sum_le_exp Φ hc₀ (fun m => (m : ℝ)) Nat.cast_zero
                    Nat.cast_nonneg).trans hET_mom.1)
                  (by positivity)
              · exact mul_le_mul_of_nonneg_right
                  ((initialPropPMF_sum_le_exp Φ hc₀ (fun m => (m : ℝ) ^ 2) (by norm_num)
                    (fun _ => sq_nonneg _)).trans hET_mom.2)
                  (by positivity)
              · exact mul_le_mul_of_nonneg_right (sum_card_mul_pow_le Φ hLLL_D hD) (by positivity)
              · exact mul_le_mul_of_nonneg_right
                  (sum_card_sq_mul_pow_le Φ hLLL_D hD (c₀ := c₀)) (sq_nonneg _)
          _ = _ := by ring
      exact propose_steps_combine hp0 hD hLLL.lll hS1_t hS23_t

end ProposeMain

end Papers.arxiv_2608_08616
