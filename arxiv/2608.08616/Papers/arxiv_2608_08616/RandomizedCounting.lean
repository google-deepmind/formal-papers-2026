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

public import Papers.arxiv_2608_08616.BudgetMarginal
public import Papers.arxiv_2608_08616.CountSetup

import Papers.arxiv_2608_08616.RandomizedCountingCore
import Papers.arxiv_2608_08616.DeterministicCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3: Randomized Approximate Counting (Theorem 1.3)

This module uses `Papers.arxiv_2608_08616.RandomizedCountingCore` (**Section 5.2.3**,
expected canonical $2$-tree size **Eq. 33** `expected_selectedTreeSize_le`, and **Lemma 5.7**
`lem:random-marginal-estimate-efficiency` `randMargEstPMF_efficiency`) and completes
**Section 5.3** (`sec:random-count-proof`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Batch-averaged product estimator (Eq. 34, `eq:random-product-estimator`)**: batch size
   `randBatchSize`, untruncated estimator `randCountUntruncPMF`, interruptible estimator
   `randCountBudget`, and explicit cutoffs `randCountQueryCap`, `randCountStepCap`, and
   `randCountTruncPMF`.
2. **Theorem 1.3 (`thm:fpras-counting-LLL`, Randomized Approximate Counting)**:
   `randomized_approximate_counting`, combining **Lemma 5.6**
   (`lem:random-marginal-estimate-correctness`), **Lemma 5.7**
   (`lem:random-marginal-estimate-efficiency`), **Lemma 3.1** (`lem:marginal-bound`), and
   telescoping **Eq. (22)** (`partitionFun_eq_prod_one_sub_marginal`) under **Condition 1.1**
   (`cond:sym-counting-LLL`) to prove exact mean `Z(𝒞)`, relative second moment
   `≤ exp(ε^2 / 20) ≤ 1 + ε^2 / 16`, Chebyshev accuracy **Eq. (35)**
   (`eq:estimator-Z-approx`, `≥ 15/16`), and Markov truncation achieving success probability
   `≥ 13/16 ≥ 3/4` with deterministic worst-case oracle-query and step bounds polynomial in
   `k, D` and `(n / ε)^2`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Batch Size, Truncation Wrapper, and One-Minus-Value Moments -/

section RandomizedCountAux

/-- Batch size `L = max 1 ⌈8 m / ((D + 1)^2 ε^2)⌉` from **Section 5.3**
(`sec:random-count-proof`). -/
@[expose] noncomputable def randBatchSize (m D : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)))

/-- Explicit worst-case oracle-query cutoff `16 × (4 m L + 1)` for **Theorem 1.3**
(`thm:fpras-counting-LLL`). -/
@[expose] noncomputable def randCountQueryCap (m D : ℕ) (ε : ℝ) : ℕ :=
  16 * (4 * m * randBatchSize m D ε + 1)

/-- Explicit worst-case time-step cutoff `16 × ((4 k + 15) m L + n + 2)` for **Theorem 1.3**
(`thm:fpras-counting-LLL`). -/
@[expose] noncomputable def randCountStepCap (n m D k : ℕ) (ε : ℝ) : ℕ :=
  16 * ((4 * k + 15) * m * randBatchSize m D ε + n + 2)

private structure BatchSizeBounds (m D : ℕ) (n ε : ℝ) : Prop where
  one_le : 1 ≤ randBatchSize m D ε
  ge_ratio : 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) ≤ (randBatchSize m D ε : ℝ)
  mul_le : (m : ℝ) * (randBatchSize m D ε : ℝ) ≤ n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2

private lemma randBatchSize_bounds {m D : ℕ} {n ε : ℝ} (hε0 : 0 < ε) (hn0 : 0 ≤ n)
    (hm_le : (m : ℝ) ≤ n * ((D : ℝ) + 1)) : BatchSizeBounds m D n ε := by
  set L : ℕ := randBatchSize m D ε
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hL_le : (L : ℝ) ≤ 1 + 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) := by
    dsimp only [L, randBatchSize]
    rcases le_total 1 (Nat.ceil (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2))) with h | h
    · rw [max_eq_right h]
      have harg_nn : (0 : ℝ) ≤ 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) := by positivity
      linarith [Nat.ceil_lt_add_one harg_nn]
    · rw [max_eq_left h]
      simp only [Nat.cast_one, le_add_iff_nonneg_right]
      positivity
  have hD1_pos : (0 : ℝ) < ((D : ℝ) + 1) ^ 2 := by positivity
  have h2 : (m : ℝ) * (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)) ≤ 8 * n ^ 2 / ε ^ 2 := by
    have hsq : (m : ℝ) ^ 2 ≤ n ^ 2 * ((D : ℝ) + 1) ^ 2 := by
      have h := mul_le_mul hm_le hm_le (Nat.cast_nonneg m) (by positivity)
      linarith
    have heq : (m : ℝ) * (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)) =
        8 * ((m : ℝ) ^ 2 / ((D : ℝ) + 1) ^ 2) / ε ^ 2 := by
      field_simp [ne_of_gt hD1_pos, ne_of_gt hε0]
    rw [heq]
    have hdiv : (m : ℝ) ^ 2 / ((D : ℝ) + 1) ^ 2 ≤ n ^ 2 := (div_le_iff₀ hD1_pos).mpr (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
  have h1 := mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m)
  rw [mul_add, mul_one] at h1
  exact ⟨hL1, hL_ge, by linarith⟩

private lemma exp_eps_sq_div_20_sub_one_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (ε ^ 2 / 20) - 1 ≤ ε ^ 2 / 16 := by
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < 1 - ε ^ 2 / 20 := by linarith
  have hinv : Real.exp (ε ^ 2 / 20) ≤ (1 - ε ^ 2 / 20)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) hpos, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(ε ^ 2 / 20))]
  have hprod1 : 1 ≤ (1 - ε ^ 2 / 20) * (1 + ε ^ 2 / 16) := by
    have hpoly : (1 - ε ^ 2 / 20) * (1 + ε ^ 2 / 16) = 1 + ε ^ 2 * (1 / 80 - ε ^ 2 / 320) := by
      ring
    have hnn : 0 ≤ ε ^ 2 * (1 / 80 - ε ^ 2 / 320) := mul_nonneg (sq_nonneg ε) (by linarith)
    linarith
  have hinv_le : (1 - ε ^ 2 / 20)⁻¹ ≤ 1 + ε ^ 2 / 16 := by
    have h := mul_le_mul_of_nonneg_left hprod1 (inv_nonneg.mpr hpos.le)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h
  linarith

private lemma costMap_one_sub_moments (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ) :
    CostedMomentsEq (costMap 1 (fun r => 1 - r) μ)
      (1 - pmfMean μ)
      (1 - 2 * pmfMean μ + pmfSecondMoment μ)
      (pmfExpQueries μ)
      (pmfExpSteps μ + 1) := by
  let g : CostedOutcome ℝ → CostedOutcome ℝ := fun z => ⟨1 - z.val, z.queries, z.steps + 1⟩
  have hdef : costMap 1 (fun r => 1 - r) μ = μ.map g := rfl
  have hsq_in : Summable (fun z : CostedOutcome ℝ => (μ z).toReal * (1 - z.val) ^ 2) :=
    (((pmf_toReal_summable μ).sub (hfin.summable_val.mul_left 2)).add hfin.summable_sq).congr
      fun z => by ring
  have hsq := pmfExp_map_nonneg μ g (f := fun z => z.val ^ 2) (fun _ => sq_nonneg _) hsq_in
  have habs_in : Summable (fun z : CostedOutcome ℝ => (μ z).toReal * |1 - z.val|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun z => by
        have h1 : |1 - z.val| ≤ 1 + |z.val| := by simpa [abs_neg] using abs_sub (1 : ℝ) z.val
        nlinarith [pmf_toReal_nonneg μ z])
      ((pmf_toReal_summable μ).add hfin.summable_abs)
  have hval := pmfExp_map_of_abs μ g (f := fun z => z.val) habs_in
  have hq := costMap_queries 1 (fun r => 1 - r) hfin.summable_queries
  have ht := costMap_steps 1 (fun r => 1 - r) hfin.summable_steps
  refine ⟨⟨hdef ▸ hsq.1, hq.1, ht.1⟩, ?_, ?_, hq.2, by simpa only [Nat.cast_one] using ht.2⟩
  · rw [pmfMean_def, hdef, hval.2]
    have hcongr : ∀ z : CostedOutcome ℝ, ((fun w : CostedOutcome ℝ => w.val) ∘ g) z = 1 - z.val :=
      fun _ => rfl
    rw [pmfExp_congr μ hcongr,
      pmfExp_sub μ ((pmf_toReal_summable μ).mul_right 1) hfin.summable_val,
      pmfExp_const, ← pmfMean_def]
  · rw [pmfSecondMoment_def, hdef, hsq.2]
    have h2 : Summable (fun z : CostedOutcome ℝ => (μ z).toReal * (2 * z.val)) :=
      (hfin.summable_val.mul_left 2).congr fun z => by ring
    have h12 : Summable (fun z : CostedOutcome ℝ => (μ z).toReal * (1 - 2 * z.val)) :=
      (((pmf_toReal_summable μ).mul_right 1).sub h2).congr fun z => (mul_sub _ _ _).symm
    have hcongr : ∀ z : CostedOutcome ℝ,
        ((fun w : CostedOutcome ℝ => w.val ^ 2) ∘ g) z = (1 - 2 * z.val) + z.val ^ 2 :=
      fun z => by dsimp only [Function.comp_apply, g]; ring
    rw [pmfExp_congr μ hcongr, pmfExp_add μ h12 hfin.summable_sq,
      pmfExp_sub μ ((pmf_toReal_summable μ).mul_right 1) h2,
      pmfExp_const, pmfExp_mul_left, ← pmfMean_def, ← pmfSecondMoment_def]

private lemma pmfProb_not_le_of_markov {α : Type*} (ν : PMF α) (f : α → ℕ) (cap : ℕ)
    (hsumm : Summable (fun s => (ν s).toReal * (f s : ℝ)))
    (hcap_pos : (0 : ℝ) < (cap : ℝ)) (hbound : 16 * pmfExp ν (fun s => (f s : ℝ)) ≤ (cap : ℝ)) :
    pmfProb ν (fun s => ¬f s ≤ cap) ≤ 1 / 16 := by
  have hsub : pmfProb ν (fun s => ¬f s ≤ cap) ≤ pmfProb ν (fun s => (cap : ℝ) ≤ (f s : ℝ)) :=
    pmfProb_mono ν fun s hs => by exact_mod_cast (by omega : cap ≤ f s)
  have hm := pmf_markov ν (f := fun s => (f s : ℝ)) (fun _ => Nat.cast_nonneg _) hsumm hcap_pos
  refine hsub.trans (hm.trans ?_)
  rw [div_le_iff₀ hcap_pos]; linarith

/-- Apply the query and time cutoffs to an estimator with arbitrary output
representation. The decoding belongs only to the statement of its accuracy. -/
lemma budgeted_prob_good_ge {α : Type*} {Q_cap T_cap : ℕ} {ν : CostedPMF α} {M : Budgeted α}
    (decode : α → ℝ) (dflt : α)
    (h : M.Agrees ν Q_cap T_cap)
    {Z ε : ℝ} (hfin : HasFiniteCost ν)
    (hcheb : pmfProb ν (fun s => ε * Z ≤ |decode s.val - Z|) ≤ 1 / 16)
    (hQ_pos : (0 : ℝ) < (Q_cap : ℝ)) (hq_bound : 16 * pmfExpQueries ν ≤ (Q_cap : ℝ))
    (hT_pos : (0 : ℝ) < (T_cap : ℝ)) (ht_bound : 16 * pmfExpSteps ν ≤ (T_cap : ℝ)) :
    pmfProb (M.finish Q_cap T_cap dflt)
      (fun s => (1 - ε) * Z ≤ decode s.val ∧ decode s.val ≤ (1 + ε) * Z) ≥ 13 / 16 := by
  have hmarkov_q : pmfProb ν (fun s => ¬s.queries ≤ Q_cap) ≤ 1 / 16 :=
    pmfProb_not_le_of_markov ν CostedOutcome.queries Q_cap hfin.summable_queries hQ_pos hq_bound
  have hmarkov_t : pmfProb ν (fun s => ¬s.steps ≤ T_cap) ≤ 1 / 16 :=
    pmfProb_not_le_of_markov ν CostedOutcome.steps T_cap hfin.summable_steps hT_pos ht_bound
  let g : CostedOutcome α → ℝ :=
    fun s => decode (if s.queries ≤ Q_cap ∧ s.steps ≤ T_cap then s.val else dflt)
  rw [h.finish_prob dflt (fun x => (1 - ε) * Z ≤ decode x ∧ decode x ≤ (1 + ε) * Z)]
  have hbad_le :
      pmfProb ν (fun s => ¬((1 - ε) * Z ≤ g s ∧ g s ≤ (1 + ε) * Z)) ≤ 3 / 16 := by
    have himp : pmfProb ν (fun s => ¬((1 - ε) * Z ≤ g s ∧ g s ≤ (1 + ε) * Z)) ≤
        pmfProb ν (fun s => (ε * Z ≤ |decode s.val - Z| ∨ ¬s.queries ≤ Q_cap) ∨
          ¬s.steps ≤ T_cap) := by
      refine pmfProb_mono ν fun s hbad => ?_
      by_cases hq : s.queries ≤ Q_cap
      · by_cases ht : s.steps ≤ T_cap
        · refine Or.inl (Or.inl ?_)
          have hgs : g s = decode s.val := by simp [g, hq, ht]
          rw [hgs] at hbad
          by_contra hlt
          push Not at hlt
          have habs := abs_lt.mp hlt
          exact hbad ⟨by linarith, by linarith⟩
        · exact Or.inr ht
      · exact Or.inl (Or.inr hq)
    have hu1 := pmfProb_union_le ν (fun s => ε * Z ≤ |decode s.val - Z| ∨ ¬s.queries ≤ Q_cap)
      (fun s => ¬s.steps ≤ T_cap)
    have hu2 := pmfProb_union_le ν (fun s => ε * Z ≤ |decode s.val - Z|)
      (fun s => ¬s.queries ≤ Q_cap)
    linarith
  have hcomp := pmfProb_compl ν (fun s => (1 - ε) * Z ≤ g s ∧ g s ≤ (1 + ε) * Z)
  linarith

end RandomizedCountAux

/-! ### 2. Untruncated Product Estimator (Eq. 34) and Theorem 1.3 -/

section RandomizedCountMain

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

/-- Untruncated randomized product estimator `Z̃_Φ` (**Eq. 34**,
`eq:random-product-estimator`). -/
@[expose] noncomputable def randCountUntruncPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D : ℕ) (ε : ℝ) : CostedPMF ℝ :=
  let N := domainProduct Q
  let A := childScan (𝒞.sort (· ≤ ·)) ∅
  let L := randBatchSize 𝒞.card D ε
  let factors := A.1.map fun e =>
    costMap 1 (fun r => 1 - r) (costIidAvg (randMargEstPMF Φ e.1 e.2) L)
  costMap (1 + N.2 + A.2) (fun x => (N.1 : ℝ) * x) (costProdList 1 factors)

/-- Section 5.3 with an interruptible product, including the initial scaling computation
and the prefix construction. A timeout in any recursive call stops the entire computation. -/
@[expose] noncomputable def randCountBudgetWith (m : DrawMode) (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (D : ℕ) (ε : ℝ) : Budgeted ℝ :=
  (Budgeted.scan (fun v n => n * Fintype.card (Q v)) Finset.univ.toList 1).bind fun N =>
    (Budgeted.children (𝒞.sort (· ≤ ·)) ∅).bind fun A =>
      let L := randBatchSize 𝒞.card D ε
      let factors := A.map fun e =>
        ((Budgeted.marginal m Φ e.1 e.2).average L).map 1 (fun r => 1 - r)
      (Budgeted.product 1 factors).map 1 (fun x => (N : ℝ) * x)

/-- The ideal estimator law is preserved before interruption in either draw model. -/
theorem randCountBudget_realizes {m : DrawMode} (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (ε : ℝ) :
    (randCountBudgetWith m Φ 𝒞 D ε).Realizes m (randCountUntruncPMF Φ 𝒞 D ε) := by
  rw [randCountBudgetWith, randCountUntruncPMF, domainProduct, Budgeted.prep_cost]
  refine (Budgeted.scan_computes _ _ _).then_realizes ?_
  refine (Budgeted.children_computes _ _).then_realizes ?_
  refine Budgeted.Realizes.map (Budgeted.product_realizes _ _ ?_) _ _
  intro e he
  obtain ⟨hs, hr⟩ := childScan_root_mem 𝒞 he
  exact ((Budgeted.marginal_realizes hq Φ hLLL hD _ hs _ hr).average _).map _ _

/-- Section 5.3 with uniform variable draws as primitive operations. -/
@[expose] noncomputable def randCountBudget (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D : ℕ) (ε : ℝ) : Budgeted ℝ :=
  randCountBudgetWith .primitive Φ 𝒞 D ε

/-- For every pair of budgets, the completed runs have the same result and counters
as the unrestricted runs fitting the budgets. -/
theorem randCountBudget_implements (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (ε : ℝ) :
    (randCountBudget Φ 𝒞 D ε).Implements (randCountUntruncPMF Φ 𝒞 D ε) :=
  (randCountBudget_realizes (m := .primitive) (fun _ => trivial) Φ hLLL hD ε).primitive

/-- The time budget in the fair-bit version is scaled by the expected overhead per draw.
The query budget is unchanged. Both budgets are enforced during execution. -/
@[expose] noncomputable def randCountCapped (m : DrawMode) (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (D k : ℕ) (ε : ℝ) : CostedPMF ℝ :=
  (randCountBudgetWith m Φ 𝒞 D ε).finish (randCountQueryCap 𝒞.card D ε)
    (m.factor * randCountStepCap (Fintype.card V) 𝒞.card D k ε) 0

/-- The bounded estimator of Theorem 1.3 returns zero on interruption, keeping the
actual query and step counts up to the interrupted instruction. -/
@[expose] noncomputable def randCountTruncPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D k : ℕ) (ε : ℝ) : CostedPMF ℝ :=
  randCountCapped .primitive Φ 𝒞 D k ε

private noncomputable def randCountFactor (Φ : CSPFormula V Q C) (𝒞 : Finset C) (L : ℕ)
    (i : Fin (𝒞.sort (· ≤ ·)).length) : CostedPMF ℝ :=
  let L_C : List C := 𝒞.sort (· ≤ ·)
  costMap 1 (fun r => 1 - r)
    (costIidAvg (randMargEstPMF Φ ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) L)

private structure RandCountFactorSpec (Φ : CSPFormula V Q C) (𝒞 : Finset C) (L k : ℕ) (p : ℝ)
    (i : Fin (𝒞.sort (· ≤ ·)).length) : Prop where
  finite : HasFiniteMoments (randCountFactor Φ 𝒞 L i)
  mean :
    pmfMean (randCountFactor Φ 𝒞 L i) =
      1 - Φ.marginalViolProb (((𝒞.sort (· ≤ ·)).take (i.1 + 1)).toFinset)
        ((𝒞.sort (· ≤ ·))[i.1]'i.2)
  secondMoment_le :
    pmfSecondMoment (randCountFactor Φ 𝒞 L i) ≤
      (1 - Φ.marginalViolProb (((𝒞.sort (· ≤ ·)).take (i.1 + 1)).toFinset)
        ((𝒞.sort (· ≤ ·))[i.1]'i.2)) ^ 2 * Real.exp (4 * p / (L : ℝ))
  expQueries_le : pmfExpQueries (randCountFactor Φ 𝒞 L i) ≤ 4 * (L : ℝ)
  expSteps_le : pmfExpSteps (randCountFactor Φ 𝒞 L i) + 2 ≤ (4 * (k : ℝ) + 15) * (L : ℝ)

private lemma one_sub_avg_secondMoment_le {μ : CostedPMF ℝ} {L : ℕ} {p : ℝ}
    (hfin : HasFiniteMoments μ) (hL1 : 1 ≤ L) (hp0 : 0 ≤ p)
    (hmean_le : pmfMean μ ≤ 1.2 * p) (hp_lt : p < 1 / 40) (hsq_le : pmfSecondMoment μ ≤ 3 * p) :
    pmfSecondMoment (costMap 1 (fun r => 1 - r) (costIidAvg μ L)) ≤
      (1 - pmfMean μ) ^ 2 * Real.exp (4 * p / (L : ℝ)) := by
  have havg := costIidAvg_moments μ hfin hL1
  have hmap := costMap_one_sub_moments _ havg.finite
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have h1mr_gt : (97 / 100 : ℝ) < 1 - pmfMean μ := by linarith
  have hvar_eq : pmfSecondMoment (costMap 1 (fun r => 1 - r) (costIidAvg μ L)) -
        (1 - pmfMean μ) ^ 2 = (pmfSecondMoment μ - (pmfMean μ) ^ 2) / (L : ℝ) := by
    rw [hmap.secondMoment, havg.mean]
    linarith [havg.variance]
  have hvar_le : pmfSecondMoment (costMap 1 (fun r => 1 - r) (costIidAvg μ L)) -
      (1 - pmfMean μ) ^ 2 ≤ 3 * p / (L : ℝ) := by
    rw [hvar_eq]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (pmfMean μ)]) hLpos.le
  have h34 : (3 / 4 : ℝ) ≤ (1 - pmfMean μ) ^ 2 := by
    have hsq : (97 / 100 : ℝ) ^ 2 ≤ (1 - pmfMean μ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1mr_gt.le 2
    linarith
  have hmul := mul_le_mul_of_nonneg_left h34 (div_nonneg (by linarith : (0 : ℝ) ≤ 4 * p) hLpos.le)
  have hring : 4 * p / (L : ℝ) * (3 / 4 : ℝ) = 3 * p / (L : ℝ) := by ring
  have h1add : 1 + 4 * p / (L : ℝ) ≤ Real.exp (4 * p / (L : ℝ)) := by
    linarith [Real.add_one_le_exp (4 * p / (L : ℝ))]
  have hle1 : pmfSecondMoment (costMap 1 (fun r => 1 - r) (costIidAvg μ L)) ≤
      (1 - pmfMean μ) ^ 2 * (1 + 4 * p / (L : ℝ)) := by nlinarith
  exact hle1.trans (mul_le_mul_of_nonneg_left h1add (sq_nonneg _))

private lemma randCount_factor_spec (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k L : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hL1 : 1 ≤ L) (i : Fin (𝒞.sort (· ≤ ·)).length) :
    RandCountFactorSpec Φ 𝒞 L k p i := by
  let L_C := 𝒞.sort (· ≤ ·)
  let 𝒞ᵢ := (L_C.take (i.1 + 1)).toFinset
  let cᵢ := L_C[i.1]'i.2
  obtain ⟨h𝒞ᵢ_sub, hcᵢ_mem⟩ : 𝒞ᵢ ⊆ 𝒞 ∧ cᵢ ∈ 𝒞ᵢ := countPrefix_mem 𝒞 i
  have hcorr := randMargEstPMF_correctness Φ hLLL hD 𝒞ᵢ h𝒞ᵢ_sub cᵢ hcᵢ_mem
  have heff := randMargEstPMF_efficiency Φ hLLL hD hk 𝒞ᵢ h𝒞ᵢ_sub cᵢ hcᵢ_mem
  have havg := costIidAvg_moments (randMargEstPMF Φ 𝒞ᵢ cᵢ) hcorr.finite hL1
  have hmap := costMap_one_sub_moments _ havg.finite
  have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒞ᵢ_sub) hcᵢ_mem
  have hp_lt := countingLLL_p_lt_inv_40 hD hLLL.lll
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  refine ⟨hmap.finite, by rw [randCountFactor, hmap.mean, havg.mean, hcorr.mean], ?_, ?_, ?_⟩
  · have hsq_le : pmfSecondMoment (randMargEstPMF Φ 𝒞ᵢ cᵢ) ≤ 3 * p :=
      hcorr.secondMoment_le.trans (by linarith [hLLL.violProb_le cᵢ (h𝒞ᵢ_sub hcᵢ_mem)])
    have h2 := one_sub_avg_secondMoment_le hcorr.finite hL1 hLLL.p_nonneg
      (by rw [hcorr.mean]; exact hmb.2) hp_lt hsq_le
    rwa [hcorr.mean] at h2
  · rw [randCountFactor, hmap.expQueries, havg.expQueries]
    exact (mul_le_mul_of_nonneg_left heff.expQueries_le hLpos.le).trans_eq (mul_comm _ _)
  · rw [randCountFactor, hmap.expSteps, havg.expSteps, mul_add, mul_one]
    have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hmul_t := mul_le_mul_of_nonneg_left heff.expSteps_le hLpos.le
    linarith

private structure RandCountUntruncSpec (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D k : ℕ) (ε : ℝ) : Prop where
  finite : HasFiniteMoments (randCountUntruncPMF Φ 𝒞 D ε)
  mean : pmfMean (randCountUntruncPMF Φ 𝒞 D ε) = (Φ.partitionFun 𝒞 : ℝ)
  secondMoment_le :
    pmfSecondMoment (randCountUntruncPMF Φ 𝒞 D ε) ≤
      (Φ.partitionFun 𝒞 : ℝ) ^ 2 * Real.exp (ε ^ 2 / 20)
  expQueries_le :
    pmfExpQueries (randCountUntruncPMF Φ 𝒞 D ε) ≤
      4 * (𝒞.card : ℝ) * (randBatchSize 𝒞.card D ε : ℝ) + 1
  expSteps_le :
    pmfExpSteps (randCountUntruncPMF Φ 𝒞 D ε) ≤
      (4 * (k : ℝ) + 15) * (𝒞.card : ℝ) * (randBatchSize 𝒞.card D ε : ℝ) +
        (Fintype.card V : ℝ) + 2

private lemma randCountUntrunc_exponent_le {m D L : ℕ} {p ε : ℝ}
    (hD : 1 ≤ D) (hLLL : CountingLLLCondition p D) (hε0 : 0 < ε) (hL1 : 1 ≤ L)
    (hL_ge : 8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2) ≤ (L : ℝ)) :
    (m : ℝ) * (4 * p / (L : ℝ)) ≤ ε ^ 2 / 20 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hcond : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hLLL
  have hpΓ_lt : p * ((D : ℝ) + 1) ^ 2 < 1 / 10 := by nlinarith
  by_cases hm0 : m = 0
  · simp only [hm0, Nat.cast_zero, zero_mul]; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hΓpos : (0 : ℝ) < ((D : ℝ) + 1) ^ 2 := by positivity
    have h1 : (m : ℝ) * (4 * p / (L : ℝ)) =
        4 * (p * ((D : ℝ) + 1) ^ 2) * ((m : ℝ) / (((D : ℝ) + 1) ^ 2 * (L : ℝ))) := by
      field_simp [ne_of_gt hLpos, ne_of_gt hΓpos]
    have h2 : (m : ℝ) / (((D : ℝ) + 1) ^ 2 * (L : ℝ)) ≤ ε ^ 2 / 8 := by
      rw [div_le_iff₀ (mul_pos hΓpos hLpos)]
      have hmul := mul_le_mul_of_nonneg_left hL_ge (mul_pos hΓpos (sq_pos_of_pos hε0)).le
      have hcancel : ((D : ℝ) + 1) ^ 2 * ε ^ 2 *
          (8 * (m : ℝ) / (((D : ℝ) + 1) ^ 2 * ε ^ 2)) = 8 * (m : ℝ) := by
        field_simp [ne_of_gt hΓpos, ne_of_gt hε0]
      rw [hcancel] at hmul; linarith
    rw [h1]
    have hmul1 := mul_le_mul_of_nonneg_right hpΓ_lt.le
      (div_nonneg hm_pos.le (mul_pos hΓpos hLpos).le)
    linarith

omit [Finite C] in
private lemma randCountUntrunc_prod_secondMoment_le (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (hε0 : 0 < ε)
    (hB : BatchSizeBounds 𝒞.card D (Fintype.card V : ℝ) ε)
    (hfac : ∀ i : Fin (𝒞.sort (· ≤ ·)).length,
      RandCountFactorSpec Φ 𝒞 (randBatchSize 𝒞.card D ε) k p i) :
    (Fintype.card (Assignment V Q) : ℝ) ^ 2 *
      ∏ i : Fin (𝒞.sort (· ≤ ·)).length,
        pmfSecondMoment (randCountFactor Φ 𝒞 (randBatchSize 𝒞.card D ε) i) ≤
      (Φ.partitionFun 𝒞 : ℝ) ^ 2 * Real.exp (ε ^ 2 / 20) := by
  set L_C := 𝒞.sort (· ≤ ·)
  set L := randBatchSize 𝒞.card D ε
  have hlenR : (L_C.length : ℝ) = (𝒞.card : ℝ) := by exact_mod_cast Finset.length_sort (· ≤ ·)
  have hZ_eq : (Φ.partitionFun 𝒞 : ℝ) = (Fintype.card (Assignment V Q) : ℝ) *
      ∏ i : Fin L_C.length,
        (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) :=
    partitionFun_eq_prod_one_sub_marginal Φ 𝒞
      (fun 𝒟 h𝒟 => Φ.partitionFun_pos_of_countingLLL (hLLL.mono h𝒟))
  have hprod_le : ∏ i : Fin L_C.length, pmfSecondMoment (randCountFactor Φ 𝒞 L i) ≤
      (∏ i : Fin L_C.length,
        (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2))) ^ 2 *
        Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ))) := by
    calc ∏ i : Fin L_C.length, pmfSecondMoment (randCountFactor Φ 𝒞 L i)
        ≤ ∏ i : Fin L_C.length,
            ((1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) ^ 2 *
              Real.exp (4 * p / (L : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => pmfExp_nonneg _ fun _ => sq_nonneg _)
            (fun i _ => (hfac i).secondMoment_le)
      _ = (∏ i : Fin L_C.length,
            (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2))) ^ 2 *
            Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.exp_nat_mul]
  have hexp_le : (L_C.length : ℝ) * (4 * p / (L : ℝ)) ≤ ε ^ 2 / 20 := by
    rw [hlenR]; exact randCountUntrunc_exponent_le hD hLLL.lll hε0 hB.one_le hB.ge_ratio
  calc (Fintype.card (Assignment V Q) : ℝ) ^ 2 *
        ∏ i : Fin L_C.length, pmfSecondMoment (randCountFactor Φ 𝒞 L i)
      ≤ (Fintype.card (Assignment V Q) : ℝ) ^ 2 *
          ((∏ i : Fin L_C.length,
            (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2))) ^ 2 *
            Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
    _ = (Φ.partitionFun 𝒞 : ℝ) ^ 2 * Real.exp ((L_C.length : ℝ) * (4 * p / (L : ℝ))) := by
        rw [hZ_eq]; ring
    _ ≤ (Φ.partitionFun 𝒞 : ℝ) ^ 2 * Real.exp (ε ^ 2 / 20) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sq_nonneg _)

private lemma randCountUntrunc_spec (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hε0 : 0 < ε)
    (hB : BatchSizeBounds 𝒞.card D (Fintype.card V : ℝ) ε) :
    RandCountUntruncSpec Φ 𝒞 D k ε := by
  set L_C := 𝒞.sort (· ≤ ·)
  have hlen : L_C.length = 𝒞.card := Finset.length_sort (· ≤ ·)
  set L := randBatchSize 𝒞.card D ε
  have hfac := fun i : Fin L_C.length => randCount_factor_spec Φ hLLL hD hk hB.one_le i
  have hprod := costProdList_moments 1 ((List.finRange L_C.length).map (randCountFactor Φ 𝒞 L))
    fun x hx => by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact (hfac i).finite
  have hscale := costMap_scale_moments (1 + Fintype.card V + 𝒞.card)
    (Fintype.card (Assignment V Q) : ℝ) hprod.finite
  have hν_eq : randCountUntruncPMF Φ 𝒞 D ε =
      costMap (1 + Fintype.card V + 𝒞.card) (fun x => (Fintype.card (Assignment V Q) : ℝ) * x)
        (costProdList 1 ((List.finRange L_C.length).map (randCountFactor Φ 𝒞 L))) := by
    simp only [randCountUntruncPMF, domainProduct_val, domainProduct_steps, childScan_val,
      childScan_steps, Finset.length_sort, List.map_map, Function.comp_def, Finset.empty_union,
      L, L_C]
    rfl
  have hZ_eq : (Φ.partitionFun 𝒞 : ℝ) = (Fintype.card (Assignment V Q) : ℝ) *
      ∏ i : Fin L_C.length,
        (1 - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) :=
    partitionFun_eq_prod_one_sub_marginal Φ 𝒞
      (fun 𝒟 h𝒟 => Φ.partitionFun_pos_of_countingLLL (hLLL.mono h𝒟))
  have hlenR : (L_C.length : ℝ) = (𝒞.card : ℝ) := by exact_mod_cast hlen
  refine ⟨hν_eq.symm ▸ hscale.finite, ?_, ?_, ?_, ?_⟩
  · rw [hν_eq, hscale.mean, hprod.mean, List.map_map, hZ_eq]
    congr 1
    have hmap : (List.finRange L_C.length).map (pmfMean ∘ randCountFactor Φ 𝒞 L) =
        (List.finRange L_C.length).map (fun i =>
          (1 : ℝ) - Φ.marginalViolProb ((L_C.take (i.1 + 1)).toFinset) (L_C[i.1]'i.2)) :=
      List.map_congr_left fun i _ => (hfac i).mean
    rw [hmap, ← Fin.prod_univ_def]
  · rw [hν_eq, hscale.secondMoment, hprod.secondMoment, List.map_map, ← Fin.prod_univ_def]
    exact randCountUntrunc_prod_secondMoment_le Φ hLLL hD hε0 hB hfac
  · rw [hν_eq, hscale.expQueries, hprod.expQueries, List.map_map]
    have hsum : ((List.finRange L_C.length).map (pmfExpQueries ∘ randCountFactor Φ 𝒞 L)).sum ≤
        (L_C.length : ℝ) * (4 * (L : ℝ)) := by
      calc _ ≤ ((List.finRange L_C.length).map (fun _ => 4 * (L : ℝ))).sum :=
            List.sum_le_sum fun i _ => (hfac i).expQueries_le
        _ = (L_C.length : ℝ) * (4 * (L : ℝ)) := by
            rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
    rw [hlenR] at hsum; linarith
  · rw [hν_eq, hscale.expSteps, hprod.expSteps, List.map_map, List.length_map, List.length_finRange]
    have hsum : ((List.finRange L_C.length).map (pmfExpSteps ∘ randCountFactor Φ 𝒞 L)).sum ≤
        (L_C.length : ℝ) * ((4 * (k : ℝ) + 15) * (L : ℝ) - 2) := by
      calc _ ≤ ((List.finRange L_C.length).map
              (fun _ => (4 * (k : ℝ) + 15) * (L : ℝ) - 2)).sum :=
            List.sum_le_sum fun i _ => by rw [Function.comp_apply]; linarith [(hfac i).expSteps_le]
        _ = (L_C.length : ℝ) * ((4 * (k : ℝ) + 15) * (L : ℝ) - 2) := by
            rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
    rw [hlenR] at hsum ⊢; push_cast; linarith

omit [Finite C] in
private lemma randCountUntrunc_chebyshev (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {ε : ℝ} {D k : ℕ} (hZ_pos : (0 : ℝ) < (Φ.partitionFun 𝒞 : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : RandCountUntruncSpec Φ 𝒞 D k ε) :
    pmfProb (randCountUntruncPMF Φ 𝒞 D ε)
      (fun s => ε * (Φ.partitionFun 𝒞 : ℝ) ≤ |s.val - (Φ.partitionFun 𝒞 : ℝ)|) ≤ 1 / 16 := by
  set Z : ℝ := (Φ.partitionFun 𝒞 : ℝ)
  have h1 := pmf_chebyshev (randCountUntruncPMF Φ 𝒞 D ε) hspec.finite (mul_pos hε0 hZ_pos)
  rw [hspec.mean] at h1
  have hexp_sub := exp_eps_sq_div_20_sub_one_le hε0 hε1
  have hvar : pmfSecondMoment (randCountUntruncPMF Φ 𝒞 D ε) - Z ^ 2 ≤ Z ^ 2 * (ε ^ 2 / 16) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_sub (sq_nonneg Z)
    linarith [hspec.secondMoment_le]
  refine h1.trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos (mul_pos hε0 hZ_pos))]
  have hring : (1 / 16 : ℝ) * (ε * Z) ^ 2 = Z ^ 2 * (ε ^ 2 / 16) := by ring
  linarith

/-- Accuracy, query and batch-size estimates common to all implementations of
the untruncated estimator, including the integer realization. -/
theorem randCount_reference (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ := randCountUntruncPMF Φ 𝒞 D ε
    let Z : ℝ := (Φ.partitionFun 𝒞 : ℝ)
    let m : ℝ := 𝒞.card
    let n : ℝ := Fintype.card V
    let L : ℝ := randBatchSize 𝒞.card D ε
    HasFiniteCost μ ∧ pmfExpQueries μ ≤ 4 * m * L + 1 ∧
      pmfProb μ (fun s => ε * Z ≤ |s.val - Z|) ≤ 1 / 16 ∧
      m * L ≤ n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2 ∧
      pmfExpSteps μ ≤ (4 * (k : ℝ) + 15) * m * L + n + 2 := by
  have hB := randBatchSize_bounds (m := 𝒞.card) (D := D) (n := Fintype.card V)
    hε0 (Nat.cast_nonneg _) (by exact_mod_cast card_constraints_le_card_vars_mul Φ hLLL.depDeg_le)
  have hs := randCountUntrunc_spec Φ hLLL hD hk hε0 hB
  have hz : (0 : ℝ) < Φ.partitionFun 𝒞 := by
    exact_mod_cast Φ.partitionFun_pos_of_countingLLL hLLL
  exact ⟨hs.finite.toHasFiniteCost, hs.expQueries_le,
    randCountUntrunc_chebyshev Φ hz hε0 hε1 hs, hB.mul_le, hs.expSteps_le⟩

/-- A common truncation proof for both implementations of the variable draws. -/
private theorem randomized_counting_with {m : DrawMode} (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ := randCountCapped m Φ 𝒞 D k ε
    let Z : ℝ := (Φ.partitionFun 𝒞 : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    (pmfProb μ (fun s => (1 - ε) * Z ≤ s.val ∧ s.val ≤ (1 + ε) * Z) ≥ 13 / 16) ∧
    (∀ s ∈ μ.support,
      (s.queries : ℝ) ≤ 64 * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 16) ∧
    (∀ s ∈ μ.support,
      (s.steps : ℝ) ≤
        (m.factor : ℝ) *
          (16 * ((4 * (k : ℝ) + 16) * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 2))) := by
  intro μ Z n
  have hm_le : (𝒞.card : ℝ) ≤ n * ((D : ℝ) + 1) := by
    dsimp only [n]
    exact_mod_cast card_constraints_le_card_vars_mul Φ hLLL.depDeg_le
  obtain ⟨hfinite, hqueries, hcheb, hbatch, hsteps⟩ := randCount_reference Φ hLLL hD hk hε0 hε1
  have hQ_eq : (randCountQueryCap 𝒞.card D ε : ℝ) =
      16 * (4 * (𝒞.card : ℝ) * (randBatchSize 𝒞.card D ε : ℝ) + 1) := by
    dsimp only [randCountQueryCap]; push_cast; ring
  have hT_eq : (randCountStepCap (Fintype.card V) 𝒞.card D k ε : ℝ) =
      16 * ((4 * (k : ℝ) + 15) * (𝒞.card : ℝ) * (randBatchSize 𝒞.card D ε : ℝ) +
        (Fintype.card V : ℝ) + 2) := by
    dsimp only [randCountStepCap]; push_cast; ring
  have hQ_pos : (0 : ℝ) < (randCountQueryCap 𝒞.card D ε : ℝ) := by
    dsimp only [randCountQueryCap]; positivity
  have hT_pos : (0 : ℝ) < (randCountStepCap (Fintype.card V) 𝒞.card D k ε : ℝ) := by
    dsimp only [randCountStepCap]; positivity
  obtain ⟨ν, hν, hr, _⟩ := randCountBudget_realizes hq Φ hLLL hD ε
  obtain ⟨hf, hqν, htν⟩ := hr.cost hfinite
  have hmpos : (0 : ℝ) < m.factor := Nat.cast_pos.mpr m.one_le
  refine ⟨?_, ?_, ?_⟩
  · have hb := (hr.prob (fun x => ε * Z ≤ |x - Z|)).trans_le hcheb
    refine budgeted_prob_good_ge id 0 (hν _ _) hf hb hQ_pos (by linarith [hqueries]) ?_ ?_
    · rw [Nat.cast_mul]
      exact mul_pos hmpos hT_pos
    · rw [Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left htν (by norm_num : (0 : ℝ) ≤ 16)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hsteps]) hmpos.le
  · intro s hs
    have hq_le : (s.queries : ℝ) ≤ (randCountQueryCap 𝒞.card D ε : ℝ) :=
      Nat.cast_le.mpr (Budgeted.finish_bounded (randCountBudgetWith m Φ 𝒞 D ε) _ _ 0 hs).1
    linarith [hbatch]
  · intro s hs
    have ht_le := Nat.cast_le (α := ℝ) |>.mpr
      (Budgeted.finish_bounded (randCountBudgetWith m Φ 𝒞 D ε) _ _ 0 hs).2
    rw [Nat.cast_mul] at ht_le
    refine ht_le.trans (mul_le_mul_of_nonneg_left ?_ hmpos.le)
    have hmul := mul_le_mul_of_nonneg_left hbatch (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ) + 15)
    have hsize : n ≤ n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2 := by
      rw [mul_add, mul_one, add_comm _ n, add_assoc]
      exact le_add_of_nonneg_right (by unfold n; positivity)
    linarith

/-- **Theorem 1.3 (`thm:fpras-counting-LLL`, Randomized Approximate Counting)**:
under **Condition 1.1** (`cond:sym-counting-LLL`, `4 e p (D + 1)^2 ≤ 1`) with `D ≥ 1`, max
constraint width `≤ k`, and `0 < ε ≤ 1`, the truncated randomized estimator
`randCountTruncPMF Φ 𝒞 D k ε`:
1. outputs a `(1 ± ε)`-approximation to `Z(𝒞)` with probability at least `13/16` (hence `≥ 3/4`);
2. satisfies deterministic worst-case oracle-query bound
   `q ≤ 64 * (n * (D + 1) + 8 * n^2 / ε^2) + 16` (`O(n D + (n / ε)^2)`);
3. satisfies deterministic worst-case step bound
   `t ≤ 16 * ((4 * k + 16) * (n * (D + 1) + 8 * n^2 / ε^2) + 2)` (`O(k (n D + (n / ε)^2))`). -/
theorem randomized_approximate_counting (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ := randCountTruncPMF Φ 𝒞 D k ε
    let Z : ℝ := (Φ.partitionFun 𝒞 : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    (pmfProb μ (fun s => (1 - ε) * Z ≤ s.val ∧ s.val ≤ (1 + ε) * Z) ≥ 13 / 16) ∧
    (∀ s ∈ μ.support,
      (s.queries : ℝ) ≤ 64 * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 16) ∧
    (∀ s ∈ μ.support,
      (s.steps : ℝ) ≤
        16 * ((4 * (k : ℝ) + 16) * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 2)) := by
  simpa only [randCountTruncPMF, DrawMode.factor, Nat.cast_one, one_mul] using
    randomized_counting_with (m := .primitive) (fun _ => trivial) Φ hLLL hD hk hε0 hε1

/-- Theorem 1.3 with only unbiased random bits, interrupting even inside index rejection.
The extra factor counts all the bits and comparisons needed for finite random choices. -/
theorem randomized_counting_fair_bits (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k q : ℕ}
    (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ := randCountCapped (.bits q) Φ 𝒞 D k ε
    let Z : ℝ := (Φ.partitionFun 𝒞 : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    (pmfProb μ (fun s => (1 - ε) * Z ≤ s.val ∧ s.val ≤ (1 + ε) * Z) ≥ 13 / 16) ∧
    (∀ s ∈ μ.support,
      (s.queries : ℝ) ≤ 64 * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 16) ∧
    (∀ s ∈ μ.support,
      (s.steps : ℝ) ≤
        (2 * (Nat.clog 2 q + 1) : ℝ) *
          (16 * ((4 * (k : ℝ) + 16) * (n * ((D : ℝ) + 1) + 8 * n ^ 2 / ε ^ 2) + 2))) := by
  simpa only [DrawMode.factor, indexFactor, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one] using
    randomized_counting_with (m := .bits q) hq Φ hLLL hD hk hε0 hε1

end RandomizedCountMain

end Papers.arxiv_2608_08616
