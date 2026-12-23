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

public import Papers.arxiv_2608_08616.ArithmeticRun
public import Papers.arxiv_2608_08616.TreeSelection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08616.RandomizedCountingCore

/-!
# Section 5.3: paying for arithmetic on a selected tree

The tree probability and Corollary 2.6 give a geometric tail. We use a single
exponential moment to pay for the calls, linear in the tree size, and for the
schoolbook arithmetic on their results, quadratic in the tree size. These expressions
are bounds used in the proof. The program has no access to the estimates below.
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

private lemma powers_bound (n : ℕ) :
    (n : ℝ) + 1 ≤ 2 ^ n ∧ ((n : ℝ) + 1) ^ 2 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    constructor
    · nlinarith [ih.1, Nat.cast_nonneg (α := ℝ) n]
    · match n with
      | 0 => norm_num
      | 1 => norm_num
      | n + 2 =>
        have hn : (2 : ℝ) ≤ ↑(n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
        nlinarith [ih.2]

private lemma half_sum (n : ℕ) : ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  suffices ∑ j ∈ range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2) ^ n by
    rw [this]
    exact sub_le_self _ (by positivity)
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

variable [Finite C]

private lemma tree_prob_bound (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.val = some T) ≤ p * p ^ (T.card - 1) := by
  classical
  obtain ⟨hs, hr, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  rw [selectTreePMF_prob_some Φ hT]
  refine le_trans (mul_le_of_le_one_right (uniformProb_nonneg _) ?_)
    ((treeEvent_prob_le Φ h hT).trans (mul_le_mul_of_nonneg_right
      (h.violProb_le _ (hs hr)) (pow_nonneg h.p_nonneg _)))
  calc
    _ ≤ ∏ _b ∈ canonicalRejected Φ 𝒞 c₀ T, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (uniformProb_le_one _))
        fun _ _ => sub_le_self _ (uniformProb_nonneg _)
    _ = 1 := by simp

/-- The moment is zero on failed searches. The root contributes its initial factor of p. -/
theorem selectTreePMF_exponential_moment (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    (c₀ : C) {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      pmfProb (selectTreePMF Φ 𝒞 c₀) (fun z => z.val = some T) * 2 ^ (T.card - 1) ≤ 2 * p := by
  have hp := h.p_nonneg
  have he : Real.exp 1 * (D : ℝ) ^ 2 * p * 2 ≤ 1 / 2 := by
    have hd : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by gcongr; linarith
    have hc := h.lll
    unfold CountingLLLCondition at hc
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ Real.exp 1 * p by positivity)]
  have hf : ∀ T ∈ Φ.twoTrees 𝒞 c₀, T.card - 1 ∈ range 𝒞.card := by
    intro T hT
    obtain ⟨hs, hr, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
    have := card_pos.mpr ⟨_, hr⟩
    have := card_le_card hs
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hf, mul_comm 2 p]
  refine le_trans (b := p * ∑ j ∈ range 𝒞.card, (1 / 2 : ℝ) ^ j) ?_
    (mul_le_mul_of_nonneg_left (half_sum _) hp)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  let F := (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card - 1 = j)
  have hsub : F ⊆ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = j + 1) := by
    intro T hT
    obtain ⟨hm, hn⟩ := mem_filter.mp hT
    have := card_pos.mpr ⟨_, ((Φ.mem_twoTrees_iff _ _ _).mp hm).2.1⟩
    exact mem_filter.mpr ⟨hm, by omega⟩
  have hn : (F.card : ℝ) ≤ (Real.exp 1 * (D : ℝ) ^ 2) ^ j := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    simpa only [Nat.succ_sub_one] using
      card_twoTrees_size_le_exp Φ h.depDeg_le c₀ (Nat.succ_pos j)
  calc
    _ ≤ ∑ _T ∈ F, p * p ^ j * 2 ^ j := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨hm, hn⟩ := mem_filter.mp hT
      rw [← hn]
      exact mul_le_mul_of_nonneg_right (tree_prob_bound Φ h hm) (by positivity)
    _ = F.card * (p * p ^ j * 2 ^ j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp 1 * (D : ℝ) ^ 2) ^ j * (p * p ^ j * 2 ^ j) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = p * (Real.exp 1 * (D : ℝ) ^ 2 * p * 2) ^ j := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) hp

/-- Expected work budget for one marginal, given a uniform bound A on the local search. -/
@[expose] def marginalDigitBound (A D : ℕ) : ℕ := 3 * A + 128 * (D + 1) ^ 2

/-- A bound for the continuation after tree selection, including both products. -/
@[expose] def treeDigitBound (A D t : ℕ) : ℕ :=
  let r := (D + 1) ^ 2 * t
  (2 * marginalDigitBound A D + 2 * A) * r + 96 * r ^ 2

private lemma treeDigitBound_le (A D : ℕ) {t : ℕ} (ht : 0 < t) :
    (treeDigitBound A D t : ℝ) ≤
      (2 * (marginalDigitBound A D : ℝ) + 2 * A + 384 * ((D : ℝ) + 1) ^ 2) *
        ((D : ℝ) + 1) ^ 2 * 2 ^ (t - 1) := by
  obtain ⟨h₁, h₂⟩ := powers_bound (t - 1)
  have he : ((t - 1 : ℕ) : ℝ) + 1 = t := by exact_mod_cast Nat.sub_add_cancel ht
  rw [he] at h₁ h₂
  unfold treeDigitBound
  push_cast
  calc
    _ = (2 * (marginalDigitBound A D : ℝ) + 2 * A) * ((D : ℝ) + 1) ^ 2 * t +
        96 * ((D : ℝ) + 1) ^ 4 * (t : ℝ) ^ 2 := by ring
    _ ≤ (2 * (marginalDigitBound A D : ℝ) + 2 * A) * ((D : ℝ) + 1) ^ 2 * 2 ^ (t - 1) +
        96 * ((D : ℝ) + 1) ^ 4 * (4 * 2 ^ (t - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

private lemma treeDigitBound_avg (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    (c₀ : C) {p : ℝ} {D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (A : ℕ) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      pmfProb (selectTreePMF Φ 𝒞 c₀) (fun z => z.val = some T) * treeDigitBound A D T.card ≤
        2 * (A : ℝ) + 128 * ((D : ℝ) + 1) ^ 2 := by
  let B := 2 * (marginalDigitBound A D : ℝ) + 2 * A + 384 * ((D : ℝ) + 1) ^ 2
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ B * ((D : ℝ) + 1) ^ 2 * ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          pmfProb (selectTreePMF Φ 𝒞 c₀) (fun z => z.val = some T) * 2 ^ (T.card - 1) := by
      rw [mul_sum]
      refine sum_le_sum fun T hT => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (treeDigitBound_le A D
        (card_pos.mpr ⟨_, ((Φ.mem_twoTrees_iff _ _ _).mp hT).2.1⟩)) (pmfProb_nonneg _ _)
    _ ≤ B * ((D : ℝ) + 1) ^ 2 * (2 * p) :=
      mul_le_mul_of_nonneg_left (selectTreePMF_exponential_moment Φ c₀ h) (by positivity)
    _ = B * (p * ((D : ℝ) + 1) ^ 2) * 2 := by ring
    _ ≤ B * (1 / 10) * 2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (countingLLL_p_mul_sq_lt hD h.lll).le hb) (by norm_num)
    _ ≤ _ := by
      unfold B marginalDigitBound
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) A, sq_nonneg ((D : ℝ) + 1)]

/-- Expected digit cost available to the recursive stage. -/
theorem selectTreePMF_digit_budget (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {c₀ : C} {p : ℝ} {D : ℕ} (hc : c₀ ∈ 𝒞) (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    (hD : 1 ≤ D) (A : ℕ) :
    costExp 0 0 (selectTreePMF Φ 𝒞 c₀)
      (fun o => (↑(o.elim 0 fun T => treeDigitBound A D T.card) : ℝ≥0∞)) ≤
      ↑(2 * A + 128 * (D + 1) ^ 2 : ℕ) := by
  let f := fun o : Option (Finset C) => o.elim 0 fun T => treeDigitBound A D T.card
  let μ := selectTreePMF Φ 𝒞 c₀
  have hs := pmf_summable_of_finite_support (selectTreePMF_support_finite Φ 𝒞 c₀)
    (fun z => (f z.val : ℝ))
  simp only [costExp, zero_mul, zero_add]
  rw [tsum_mul_natCast_eq_ofReal μ (fun z => f z.val) hs, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq (Eq.trans ?_
    (pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc (fun T => treeDigitBound A D T.card)))) ?_
  · refine pmfExp_congr _ fun z => ?_
    cases z.val <;> simp [f]
  · push_cast
    exact treeDigitBound_avg Φ c₀ h hD A

theorem selectTreePMF_work_le (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {c₀ : C} {p : ℝ} {D k : ℕ} (hc : c₀ ∈ 𝒞) (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    (hD : 1 ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    work (selectTreePMF Φ 𝒞 c₀) ≤ ↑(4 * (k + 1) : ℕ) := by
  let := Fintype.ofFinite C
  have hz := countingLLL_p_mul_sq_lt hD h.lll
  have hp := h.p_nonneg
  have hd : p * (D : ℝ) ^ 2 < 1 / 10 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by gcongr; linarith) hp) hz
  have he := expected_selectedTreeSize_le Φ hc h.violProb_le h.depDeg_le (by linarith)
  have he' := he.trans (div_le_div_of_nonneg_right (h.violProb_le c₀ hc) (by linarith))
  have ha : ((D : ℝ) + 1) ^ 2 * (p / (1 - p * (D : ℝ) ^ 2)) ≤ 1 / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  have hs := selectTreePMF_support_finite Φ 𝒞 c₀
  have hf : HasFiniteCost (selectTreePMF Φ 𝒞 c₀) :=
    ⟨pmf_summable_of_finite_support hs _, pmf_summable_of_finite_support hs _⟩
  rw [work, hf.costExp_steps, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine (selectTreePMF_cost Φ hc h.depDeg_le hk).2.trans ?_
  have h₁ := (mul_le_mul_of_nonneg_left he' (show 0 ≤ ((D : ℝ) + 1) ^ 2 by positivity)).trans ha
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (k : ℝ) + 1 by positivity),
    Nat.cast_nonneg (α := ℝ) k]

end Papers.arxiv_2608_08616
