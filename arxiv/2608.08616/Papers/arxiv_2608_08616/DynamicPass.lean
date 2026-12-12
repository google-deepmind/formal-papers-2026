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

public import Papers.arxiv_2608_08616.DynamicPassCore

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Weighted Local-Draw Query Cancellation and Sequential Markov Kernels

This module re-exports `Papers.arxiv_2608_08616.DynamicPassCore` (the countable loop combinator
`iterLoopPMF` and coordinate-patching transports `localUnifRedrawPMF` and `localCondDrawPMF`,
where `localCondDrawPMF` is a two-point cost surrogate coupled independently with the closed-form
conditional uniform law on `ℰ_T` rather than a simulated rejection-sampling loop) and supplies
the remaining Section 6.2 infrastructure for **Algorithm 4** (`Update`, **Lemma 6.2**
`lem:samp-insert-erase-completed`) and **Theorem 1.4** (`thm:fpaus-sampling-LLL`) of Hongyang Liu,
Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou, "A Counting and Sampling Lovász Local
Lemma" (`arXiv:2608.08616v3`):

1. **Weighted local-draw query cancellation (`sum_treeWeight_mul_localCondDraw_queries`)**:
   under **Condition 1.1** (`cond:sym-counting-LLL`), proves the `ℙ[ℰ_T]`-canceling bound
   `∑_{T : ℰ_T ≠ ∅} w_T * localCondDrawExpQueries T ≤ 3` (Section 6.2, proof of **Lemma 6.2**,
   using the tree-count and reciprocal-factor bounds from the proof of **Lemma 6.3**).
2. **Sequential Markov kernel composition (`seqKernel`, `KernelTransportSpec`,
   `SeqKernelTransportSpec`, `kernel_comp_transport`, `seqKernel_transport`)**: composes a list
   of costed Markov kernels, tracking exact distribution transport and additive expected
   oracle/step cost budgets along a chain of laws `μ₀ → μ₁ → ... → μ_m`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Weighted Local-Draw Query Cancellation (Section 6.2, Proof of Lemma 6.2) -/

section LocalDrawCancellation

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

omit [∀ v, DecidableEq (Q v)] in
private lemma recProd_bounds_of_twoTree (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    (0 ≤ ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹) ∧
    (∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ H ^ T.card) := by
  intro H
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp only [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hinv_ge1 : 1 ≤ (1 - 1.2 * p)⁻¹ := by
    rw [one_le_inv₀ h1m12p]; linarith [hLLL.p_nonneg]
  have hfac : ∀ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      0 ≤ (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ∧
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ (1 - 1.2 * p)⁻¹ := fun i => by
    have h𝒟ᵢ := (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
    have hdᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i
    have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ) hdᵢ
    have hr_le : Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) ≤ 1.2 * p :=
      hmb.2.trans (by nlinarith [hLLL.violProb_le _ (h𝒟ᵢ hdᵢ)])
    exact ⟨inv_nonneg.mpr (by linarith), inv_anti₀ h1m12p (by linarith)⟩
  refine ⟨Finset.prod_nonneg fun i _ => (hfac i).1, ?_⟩
  calc ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, _
      ≤ ∏ _i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, (1 - 1.2 * p)⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => (hfac i).1) (fun i _ => (hfac i).2)
    _ = ((1 - 1.2 * p)⁻¹) ^ (nbrTwoList Φ 𝒞 c₀ T).length := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((1 - 1.2 * p)⁻¹) ^ ((D + 1) ^ 2 * T.card) :=
        pow_le_pow_right₀ hinv_ge1 (nbrTwoList_length_le Φ hLLL.depDeg_le hT)
    _ = H ^ T.card := by rw [pow_mul, hH_eq, inv_pow]

private lemma sum_inv_violProb_mul_prod_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    (hE : (treeEvent Φ 𝒞 c₀ T).Nonempty) :
    (∑ c ∈ T, (Φ.violProb c)⁻¹) * (∏ u ∈ T, Φ.violProb u) ≤ (T.card : ℝ) * p ^ (T.card - 1) := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, _⟩
  rw [Finset.sum_mul]
  calc ∑ c ∈ T, (Φ.violProb c)⁻¹ * ∏ u ∈ T, Φ.violProb u
      ≤ ∑ _c ∈ T, p ^ (T.card - 1) := by
        refine Finset.sum_le_sum fun c hcT => ?_
        have hc_pos : 0 < Φ.violProb c := by
          rcases hE with ⟨σ, hσ⟩
          have hv := (CSPFormula.mem_allViolSet_iff Φ T σ).mp (Finset.mem_inter.mp hσ).1 c hcT
          have hcard : 0 < (Φ.violSet c).card :=
            Finset.card_pos.mpr ⟨σ, (CSPFormula.mem_violSet_iff Φ c σ).mpr hv⟩
          unfold CSPFormula.violProb uniformProb
          exact div_pos (Nat.cast_pos.mpr hcard)
            (by exact_mod_cast Fintype.card_pos (α := Assignment V Q))
        rw [← Finset.mul_prod_erase T (fun u => Φ.violProb u) hcT, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
        calc ∏ u ∈ T.erase c, Φ.violProb u
            ≤ ∏ _u ∈ T.erase c, p :=
              Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
                (fun u hu => hLLL.violProb_le u (hT_sub (Finset.mem_of_mem_erase hu)))
          _ = p ^ (T.erase c).card := by simp only [Finset.prod_const]
          _ = p ^ (T.card - 1) := by rw [Finset.card_erase_of_mem hcT]
    _ = (T.card : ℝ) * p ^ (T.card - 1) := by simp only [Finset.sum_const, nsmul_eq_mul]

private lemma treeWeight_mul_localCondDrawExpQueries_le (Φ : CSPFormula V Q C)
    {𝒞 T : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    treeWeight Φ 𝒞 c₀ T *
      (if (treeEvent Φ 𝒞 c₀ T).Nonempty then localCondDrawExpQueries Φ 𝒞 c₀ T else 0) ≤
      (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card +
        ((D : ℝ) + 1) * (T.card : ℝ) * (p * H) ^ T.card := by
  intro H
  have hp_nn : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp_nn hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; rw [zpow_neg]; positivity
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  by_cases hE : (treeEvent Φ 𝒞 c₀ T).Nonempty
  · simp only [hE, ↓reduceIte]
    have hEpos : 0 < uniformProb (treeEvent Φ 𝒞 c₀ T) := by
      unfold uniformProb
      exact div_pos (by exact_mod_cast Finset.card_pos.mpr hE)
        (by exact_mod_cast Fintype.card_pos (α := Assignment V Q))
    obtain ⟨hrec_nn, hrec_le⟩ := recProd_bounds_of_twoTree Φ hLLL hD hT
    have hcancel : treeWeight Φ 𝒞 c₀ T * localCondDrawExpQueries Φ 𝒞 c₀ T =
        (((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
          (∏ c ∈ T, Φ.violProb c)) *
        (∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹) := by
      unfold treeWeight localCondDrawExpQueries
      field_simp [ne_of_gt hEpos]
    rw [hcancel]
    have hsum_cancel := sum_inv_violProb_mul_prod_le Φ hLLL hT hE
    have hfree_term : ((freeOne Φ 𝒞 c₀ T).card : ℝ) * (∏ u ∈ T, Φ.violProb u) ≤
        ((D : ℝ) + 1) * (T.card : ℝ) * p ^ T.card := by
      have hF : (freeOne Φ 𝒞 c₀ T).card ≤ (D + 1) * T.card := by
        have h1 := card_freeOne_le Φ hD hLLL.depDeg_le hT
        have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hc₀T⟩
        have hD1 : (D - 1) * T.card ≤ D * T.card := Nat.mul_le_mul_right _ (Nat.sub_le D 1)
        nlinarith
      have hprod_p : ∏ u ∈ T, Φ.violProb u ≤ p ^ T.card := by
        calc ∏ u ∈ T, Φ.violProb u
            ≤ ∏ _u ∈ T, p :=
              Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
                (fun u hu => hLLL.violProb_le u (hT_sub hu))
          _ = p ^ T.card := by simp only [Finset.prod_const]
      have hFcast : ((freeOne Φ 𝒞 c₀ T).card : ℝ) ≤ ((D : ℝ) + 1) * (T.card : ℝ) := by
        exact_mod_cast hF
      exact mul_le_mul hFcast hprod_p (Finset.prod_nonneg fun _ _ => uniformProb_nonneg _)
        (by positivity)
    have hLHS_le : ((∑ c ∈ T, (Φ.violProb c)⁻¹) + ((freeOne Φ 𝒞 c₀ T).card : ℝ)) *
          (∏ u ∈ T, Φ.violProb u) ≤
        (T.card : ℝ) * p ^ (T.card - 1) + ((D : ℝ) + 1) * (T.card : ℝ) * p ^ T.card := by
      rw [add_mul]; linarith
    have h1 := mul_le_mul hLHS_le hrec_le hrec_nn (by positivity)
    refine h1.trans_eq ?_
    rw [mul_pow]; ring
  · simp only [hE, ↓reduceIte, mul_zero]; positivity

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [LinearOrder C] in
private lemma sum_card_mul_pow_pred_le [Finite C] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card ≤ (7 / 5) * H := by
  intro H
  have hp_nn : 0 ≤ p := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp_nn hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; rw [zpow_neg]; positivity
  by_cases hp0 : p = 0
  · have hsub :
        ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card ≤ H := by
      have honly1 : ∀ T ∈ Φ.twoTrees 𝒞 c₀, T ≠ {c₀} →
          (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card = 0 := by
        intro T hT hne
        rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, hc₀T, _⟩
        have h2 : 2 ≤ T.card := by
          have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hc₀T⟩
          by_contra hlt
          push Not at hlt
          have hcard1 : T.card = 1 := by omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
          have ha : c₀ = a := Finset.mem_singleton.mp hc₀T
          exact hne (by subst ha; rfl)
        rw [hp0, zero_pow (by omega : T.card - 1 ≠ 0)]; ring
      by_cases hmem : ({c₀} : Finset C) ∈ Φ.twoTrees 𝒞 c₀
      · rw [Finset.sum_eq_single {c₀} honly1 (fun h => absurd hmem h)]
        simp only [Finset.card_singleton, Nat.cast_one, Nat.sub_self, pow_zero, pow_one,
          one_mul, le_refl]
      · rw [Finset.sum_eq_zero fun T hT => honly1 T hT (fun h => hmem (h ▸ hT))]
        exact hH_pos.le
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    have hmul : p * ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card =
        ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT1 : 1 ≤ T.card :=
        Finset.card_pos.mpr ⟨c₀, ((Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT).2.1⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hT1
      rw [hm, Nat.add_sub_cancel, mul_pow, pow_succ']; ring
    have hle : ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card ≤ (7 / 5) * p * H :=
      sum_card_mul_pow_le (c₀ := c₀) Φ hLLL hD
    rw [← hmul] at hle
    nlinarith

/-- Weighted local-draw query cancellation (Section 6.2, proof of **Lemma 6.2**,
`lem:samp-insert-erase-completed`, under **Condition 1.1**):
`∑_{T : ℰ_T ≠ ∅} w_T * localCondDrawExpQueries T ≤ 3`. -/
theorem sum_treeWeight_mul_localCondDraw_queries [Finite C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      treeWeight Φ 𝒞 c₀ T *
        (if (treeEvent Φ 𝒞 c₀ T).Nonempty then localCondDrawExpQueries Φ 𝒞 c₀ T else 0) ≤ 3 := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨hpΓ, hp_lt, hH_lt, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  rw [← hH_def] at hH_lt
  calc ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          treeWeight Φ 𝒞 c₀ T *
            (if (treeEvent Φ 𝒞 c₀ T).Nonempty then localCondDrawExpQueries Φ 𝒞 c₀ T else 0)
      ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀,
          ((T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card +
            ((D : ℝ) + 1) * (T.card : ℝ) * (p * H) ^ T.card) :=
        Finset.sum_le_sum fun T hT => treeWeight_mul_localCondDrawExpQueries_le Φ hLLL hD hT
    _ = (∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * p ^ (T.card - 1) * H ^ T.card) +
        ((D : ℝ) + 1) * ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun T _ => by ring
    _ ≤ (7 / 5) * H + ((D : ℝ) + 1) * ((7 / 5) * p * H) :=
        add_le_add (sum_card_mul_pow_pred_le Φ hLLL hD)
          (mul_le_mul_of_nonneg_left (sum_card_mul_pow_le Φ hLLL hD) (by positivity))
    _ ≤ 3 := by
        have h1m12p : 0 < 1 - 1.2 * p := by linarith
        have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
        have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
        have hpD1 : p * ((D : ℝ) + 1) ≤ p * ((D : ℝ) + 1) ^ 2 := by
          have : (D : ℝ) + 1 ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left this hLLL.p_nonneg
        nlinarith [hpΓ, hH_lt, hH_pos]

end LocalDrawCancellation

/-! ### 2. Sequential Composition of Costed Markov Kernels (`seqKernel`) -/

section SeqKernel

/-- Apply a list of costed Markov kernels sequentially to an input `x : α`. -/
@[expose] noncomputable def seqKernel {α : Type*} :
    List (α → CostedPMF α) → α → CostedPMF α
  | [], x => costPure x
  | K :: rest, x => costBind (K x) (seqKernel rest)

/-- Distribution transport and expected query/step cost specification for a costed Markov kernel
`K : α → CostedPMF α` pushing an input law `μ` to an output law `ν` with expected oracle query
budget `Q` and expected step budget `T`. -/
structure KernelTransportSpec {α : Type*} [Fintype α] (K : α → CostedPMF α)
    (μ ν : PMF α) (Q T : ℝ) : Prop where
  /-- Exact distribution transport `μ K = ν`. -/
  transport : ∀ y : α,
    ∑ x : α, (μ x).toReal * pmfProb (K x) (fun s => s.val = y) = (ν y).toReal
  /-- Finite expected oracle queries and time steps from every state `x`. -/
  finiteCost : ∀ x : α, HasFiniteCost (K x)
  /-- Average expected oracle queries under `μ` bounded by `Q`. -/
  expQueries_le : ∑ x : α, (μ x).toReal * pmfExpQueries (K x) ≤ Q
  /-- Average expected time steps under `μ` bounded by `T`. -/
  expSteps_le : ∑ x : α, (μ x).toReal * pmfExpSteps (K x) ≤ T

/-- Exact distribution transport and additive expected query/step cost specification for
`seqKernel L` along a chain of laws `μ₀ → μ₁ → ... → μ_m`. -/
structure SeqKernelTransportSpec {α : Type*} [Fintype α]
    (L : List (α → CostedPMF α)) (laws : Fin (L.length + 1) → PMF α)
    (Q_b T_b : Fin L.length → ℝ) : Prop where
  /-- Exact end-to-end distribution transport `laws 0 → laws (Fin.last L.length)`. -/
  transport : ∀ y : α,
    ∑ x : α, (laws 0 x).toReal * pmfProb (seqKernel L x) (fun s => s.val = y) =
      (laws (Fin.last L.length) y).toReal
  /-- Finite expected oracle queries and time steps from every state `x`. -/
  finiteCost : ∀ x : α, HasFiniteCost (seqKernel L x)
  /-- Average expected oracle queries bounded by `∑ i, Q_b i`. -/
  expQueries_le :
    ∑ x : α, (laws 0 x).toReal * pmfExpQueries (seqKernel L x) ≤ ∑ i : Fin L.length, Q_b i
  /-- Average expected time steps bounded by `∑ i, T_b i`. -/
  expSteps_le :
    ∑ x : α, (laws 0 x).toReal * pmfExpSteps (seqKernel L x) ≤ ∑ i : Fin L.length, T_b i

private lemma pmfExp_val_eq_sum_pmfProb {α : Type*} [Fintype α] (μ : CostedPMF α) (g : α → ℝ) :
    pmfExp μ (fun s => g s.val) = ∑ w : α, pmfProb μ (fun s => s.val = w) * g w := by
  classical
  have hpart : ∀ s : CostedOutcome α,
      (μ s).toReal * g s.val =
        ∑ w : α, ((μ s).toReal * (if s.val = w then (1 : ℝ) else 0)) * g w := fun s => by
    rw [Finset.sum_eq_single s.val]
    · simp only [↓reduceIte, mul_one]
    · intro b _ hb; simp only [Ne.symm hb, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s.val) h
  rw [pmfExp_def]
  simp_rw [hpart]
  rw [Summable.tsum_finsetSum fun w _ =>
    (pmf_indicator_summable μ (fun s => s.val = w)).mul_right (g w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tsum_mul_right, pmfProb_eq_pmfExp, pmfExp_def]

private lemma summable_val_of_fintype_nonneg {α : Type*} [Finite α] (μ : CostedPMF α)
    {g : α → ℝ} (hg : ∀ w, 0 ≤ g w) :
    Summable (fun s : CostedOutcome α => (μ s).toReal * g s.val) := by
  let _ : Fintype α := Fintype.ofFinite α
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · let M := Finset.univ.sup' hne g
    exact Summable.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (hg _))
      (fun s => mul_le_mul_of_nonneg_left
        (Finset.le_sup' g (Finset.mem_univ s.val)) ENNReal.toReal_nonneg)
      ((pmf_toReal_summable μ).mul_right M)
  · exact summable_of_ne_finset_zero (s := ∅) fun s _ =>
      (hne ⟨s.val, Finset.mem_univ s.val⟩).elim

private lemma sum_push_weighted {α : Type*} [Fintype α] (μ ν : α → ℝ) (P : α → α → ℝ)
    (hpush : ∀ w : α, ∑ x : α, μ x * P x w = ν w) (f : α → ℝ) :
    ∑ x : α, μ x * (∑ w : α, P x w * f w) = ∑ w : α, ν w * f w := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← hpush w, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

private structure CostBindDecomp {α : Type*} [Fintype α]
    (μ : CostedPMF α) (K : α → CostedPMF α) : Prop where
  prob : ∀ y : α, pmfProb (costBind μ K) (fun s => s.val = y) =
    ∑ w : α, pmfProb μ (fun s => s.val = w) * pmfProb (K w) (fun s => s.val = y)
  finiteCost : HasFiniteCost (costBind μ K)
  expQueries : pmfExpQueries (costBind μ K) =
    pmfExpQueries μ + ∑ w : α, pmfProb μ (fun s => s.val = w) * pmfExpQueries (K w)
  expSteps : pmfExpSteps (costBind μ K) =
    pmfExpSteps μ + ∑ w : α, pmfProb μ (fun s => s.val = w) * pmfExpSteps (K w)

private lemma costBind_fintype_decompose {α : Type*} [Fintype α]
    (μ : CostedPMF α) (K : α → CostedPMF α)
    (hμ : HasFiniteCost μ) (hK : ∀ w, HasFiniteCost (K w)) :
    CostBindDecomp μ K := by
  have hq_nn : ∀ w : α, 0 ≤ pmfExpQueries (K w) := fun w =>
    pmfExp_nonneg (K w) fun _ => Nat.cast_nonneg _
  have ht_nn : ∀ w : α, 0 ≤ pmfExpSteps (K w) := fun w =>
    pmfExp_nonneg (K w) fun _ => Nat.cast_nonneg _
  have hq := costBind_queries μ K hμ.summable_queries
    (fun w => (hK w).summable_queries) (summable_val_of_fintype_nonneg μ hq_nn)
  have ht := costBind_steps μ K hμ.summable_steps
    (fun w => (hK w).summable_steps) (summable_val_of_fintype_nonneg μ ht_nn)
  refine ⟨fun y => ?_, ⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [pmfProb_costBind (P := fun z => z = y)]
    exact pmfExp_val_eq_sum_pmfProb μ (fun w => pmfProb (K w) (fun z => z.val = y))
  · rw [hq.2, pmfExp_val_eq_sum_pmfProb μ (fun w => pmfExpQueries (K w))]
  · rw [ht.2, pmfExp_val_eq_sum_pmfProb μ (fun w => pmfExpSteps (K w))]

/-- Two-step composition of costed Markov kernels preserves exact distribution transport and
adds expected oracle query and step budgets. -/
theorem kernel_comp_transport {α : Type*} [Fintype α]
    {K₁ K₂ : α → CostedPMF α} {μ₁ μ₂ μ₃ : PMF α} {Q₁ Q₂ T₁ T₂ : ℝ}
    (h₁ : KernelTransportSpec K₁ μ₁ μ₂ Q₁ T₁) (h₂ : KernelTransportSpec K₂ μ₂ μ₃ Q₂ T₂) :
    KernelTransportSpec (fun x => costBind (K₁ x) K₂) μ₁ μ₃ (Q₁ + Q₂) (T₁ + T₂) := by
  have hdec := fun x => costBind_fintype_decompose (K₁ x) K₂ (h₁.finiteCost x) h₂.finiteCost
  have hpush := sum_push_weighted (fun x => (μ₁ x).toReal) (fun w => (μ₂ w).toReal)
    (fun x w => pmfProb (K₁ x) (fun s => s.val = w)) h₁.transport
  refine ⟨fun y => ?_, fun x => (hdec x).finiteCost, ?_, ?_⟩
  · simp_rw [(hdec _).prob y]
    rw [hpush (fun w => pmfProb (K₂ w) (fun s => s.val = y))]
    exact h₂.transport y
  · simp_rw [(hdec _).expQueries, mul_add, Finset.sum_add_distrib]
    rw [hpush (fun w => pmfExpQueries (K₂ w))]
    linarith [h₁.expQueries_le, h₂.expQueries_le]
  · simp_rw [(hdec _).expSteps, mul_add, Finset.sum_add_distrib]
    rw [hpush (fun w => pmfExpSteps (K₂ w))]
    linarith [h₁.expSteps_le, h₂.expSteps_le]

private lemma costPure_transport {α : Type*} [Fintype α] (μ : PMF α) :
    KernelTransportSpec (costPure (α := α)) μ μ 0 0 := by
  classical
  refine ⟨fun y => ?_, costPure_hasFiniteCost, ?_, ?_⟩
  · have hprob : ∀ x : α, pmfProb (costPure x) (fun s => s.val = y) = if x = y then 1 else 0 :=
      fun x => pmfProb_costPure x (fun s => s.val = y)
    simp_rw [hprob]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, mul_one]
    · intro x _ hx; simp only [hx, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  · simp_rw [pmfExpQueries_costPure, mul_zero, Finset.sum_const_zero, le_refl]
  · simp_rw [pmfExpSteps_costPure, mul_zero, Finset.sum_const_zero, le_refl]

private lemma seqKernel_kernelTransport {α : Type*} [Fintype α]
    (L : List (α → CostedPMF α)) (laws : Fin (L.length + 1) → PMF α)
    (Q_b T_b : Fin L.length → ℝ)
    (hstep : ∀ i : Fin L.length,
      KernelTransportSpec (L[i.1]'i.2) (laws i.castSucc) (laws i.succ) (Q_b i) (T_b i)) :
    KernelTransportSpec (seqKernel L) (laws 0) (laws (Fin.last L.length))
      (∑ i : Fin L.length, Q_b i) (∑ i : Fin L.length, T_b i) := by
  induction L with
  | nil =>
    have h0 : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    simpa only [seqKernel, List.length_nil, h0, Finset.univ_eq_empty, Finset.sum_empty] using
      costPure_transport (laws 0)
  | cons K rest ih =>
    have hhead : KernelTransportSpec K (laws 0) (laws (Fin.succ 0)) (Q_b 0) (T_b 0) := hstep 0
    have htail := ih (fun i => laws i.succ) (fun i => Q_b i.succ) (fun i => T_b i.succ)
      (fun i => hstep i.succ)
    have hcomp := kernel_comp_transport hhead htail
    have hQ : ∑ i : Fin (K :: rest).length, Q_b i = Q_b 0 + ∑ i : Fin rest.length, Q_b i.succ :=
      Fin.sum_univ_succ Q_b
    have hT : ∑ i : Fin (K :: rest).length, T_b i = T_b 0 + ∑ i : Fin rest.length, T_b i.succ :=
      Fin.sum_univ_succ T_b
    have hlast : (Fin.last rest.length).succ = Fin.last (K :: rest).length := Fin.ext rfl
    rw [hQ, hT, ← hlast]
    exact hcomp

/-- Exact distribution transport and additive expected query/step cost along a chain of laws
`μ₀ → μ₁ → ... → μ_m` for `seqKernel`. -/
theorem seqKernel_transport {α : Type*} [Fintype α]
    (L : List (α → CostedPMF α)) (laws : Fin (L.length + 1) → PMF α)
    (Q_b T_b : Fin L.length → ℝ)
    (hstep : ∀ i : Fin L.length,
      KernelTransportSpec (L[i.1]'i.2) (laws i.castSucc) (laws i.succ) (Q_b i) (T_b i)) :
    SeqKernelTransportSpec L laws Q_b T_b :=
  let h := seqKernel_kernelTransport L laws Q_b T_b hstep
  ⟨h.transport, h.finiteCost, h.expQueries_le, h.expSteps_le⟩

end SeqKernel

end Papers.arxiv_2608_08616
