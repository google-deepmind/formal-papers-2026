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

public import Papers.arxiv_2608_08616.AlternateExpansion
public import Papers.arxiv_2608_08616.RecipSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Randomized Marginal Estimator (Algorithm 2 & Lemma 5.6)

This module formalizes **Algorithm 2** (`Alg:random-marginal-estimate`, `RandMargEst`) and
**Lemma 5.6** (`lem:random-marginal-estimate-correctness`) in **Section 5.2** of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Singleton reciprocal estimator (Section 5.2.1, Eq. 27)**: `singletonViolPMF`,
   `singletonRecipPMF`, and `singletonRecipPMF_moments` (`eq:singleton-reciprocal-moments`),
   derived via **Lemma 5.4** (`lem:reciprocal-correctness`, `recipSeriesPMF_correctness`).
2. **Finite-support monadic moment calculus**: `costMap_scale_moments`, `CostBindMomentsSpec`,
   and `costBind_finite_moments`.
3. **Algorithm 2 (`Alg:random-marginal-estimate`, `RandMargEst`)**: `randMargEstPMF` defined by
   strong recursion on `𝒞.card`, Stage-2 branch `randMargEstTreePMF` and `randMargEstCont`,
   unfolding equation `randMargEstPMF_eq_costBind`, and Stage-1 expectation collapse
   `pmfExp_selectTreePMF_eq_sum_twoTrees`.
4. **Lemma 5.6 (`lem:random-marginal-estimate-correctness`, Eq. 30)**: `RandMargEstSpec` and
   `randMargEstPMF_correctness` proving under **Condition 1.1** (`cond:sym-counting-LLL`) that
   `randMargEstPMF Φ 𝒟 c₀` has finite second moment and expected costs, is unbiased
   (`E[R̂] = r_{𝒟, c₀}`, via **Lemma 5.1**), satisfies `E[R̂^2] ≤ 3 p_{c₀}` (Eq. 31–32, via
   **Lemma 5.5** and Lagrange inversion), and satisfies `Pr[R̂ ≠ 0] ≤ p_{c₀}`.
-/

public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2608_08616

/-! ### 1. Singleton Reciprocal Estimator (Section 5.2.1, Eq. 27) -/

section SingletonEst

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Single independent violation test `1[¬b]` for constraint `b` (1 oracle query, 1 step). -/
@[expose] noncomputable def singletonViolPMF (Φ : CSPFormula V Q C) (b : C) : CostedPMF ℝ :=
  (uniformPMF (Assignment V Q)).map
    (fun σ => ⟨if Φ.violates b σ then (1 : ℝ) else 0, 1, 1⟩)

/-- Singleton reciprocal estimator `RecipEst({b}, b)` (**Eq. 27**,
`eq:singleton-reciprocal-moments`): waiting count `N_b` of independent product trials through
the first satisfying assignment. -/
@[expose] noncomputable def singletonRecipPMF (Φ : CSPFormula V Q C) (b : C) : CostedPMF ℝ :=
  recipSeriesPMF (singletonViolPMF Φ b)

/-- Exact moments and expected costs of the single violation indicator `singletonViolPMF Φ b`. -/
lemma singletonViolPMF_moments (Φ : CSPFormula V Q C) (b : C) :
    CostedMomentsEq (singletonViolPMF Φ b) (Φ.violProb b) (Φ.violProb b) 1 1 := by
  let U : PMF (Assignment V Q) := uniformPMF (Assignment V Q)
  let g : Assignment V Q → CostedOutcome ℝ :=
    fun σ => ⟨if Φ.violates b σ then (1 : ℝ) else 0, 1, 1⟩
  have hprob : pmfExp U (fun σ => if Φ.violates b σ then (1 : ℝ) else 0) = Φ.violProb b := by
    rw [← pmfProb_eq_pmfExp, pmfProb_uniformOfFintype]
    rfl
  have hsq := pmfExp_map_nonneg U g (f := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    (hasSum_fintype _).summable
  have hval := pmfExp_map_of_abs U g (f := fun z => z.val) (hasSum_fintype _).summable
  have hq := pmfExp_map_nonneg U g (f := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _)
    (hasSum_fintype _).summable
  have ht := pmfExp_map_nonneg U g (f := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _)
    (hasSum_fintype _).summable
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [pmfMean_def, singletonViolPMF, hval.2]
    exact hprob
  · rw [pmfSecondMoment_def, singletonViolPMF, hsq.2]
    have hcongr : ∀ σ : Assignment V Q,
        ((fun z : CostedOutcome ℝ => z.val ^ 2) ∘ g) σ =
          if Φ.violates b σ then (1 : ℝ) else 0 := fun σ => by
      dsimp only [Function.comp_apply, g]
      split_ifs <;> norm_num
    rw [pmfExp_congr U hcongr]
    exact hprob
  · rw [pmfExpQueries_def, singletonViolPMF, hq.2]
    have hcongr : ∀ σ : Assignment V Q,
        ((fun z : CostedOutcome ℝ => (z.queries : ℝ)) ∘ g) σ = 1 := fun _ => by
      dsimp only [Function.comp_apply, g]
      exact Nat.cast_one
    rw [pmfExp_congr U hcongr, pmfExp_const]
  · rw [pmfExpSteps_def, singletonViolPMF, ht.2]
    have hcongr : ∀ σ : Assignment V Q,
        ((fun z : CostedOutcome ℝ => (z.steps : ℝ)) ∘ g) σ = 1 := fun _ => by
      dsimp only [Function.comp_apply, g]
      exact Nat.cast_one
    rw [pmfExp_congr U hcongr, pmfExp_const]

/-- Nonzero output probability of `singletonViolPMF Φ b` equals `p_b`. -/
lemma singletonViolPMF_nonzeroProb (Φ : CSPFormula V Q C) (b : C) :
    pmfNonzeroProb (singletonViolPMF Φ b) = Φ.violProb b := by
  rw [pmfNonzeroProb_def, singletonViolPMF, pmfProb_map]
  have hcongr : ∀ σ : Assignment V Q,
      ((if Φ.violates b σ then (1 : ℝ) else 0) ≠ 0) ↔ Φ.violates b σ = true := fun σ => by
    cases Φ.violates b σ <;> simp
  rw [pmfProb_congr _ hcongr, pmfProb_uniformOfFintype]
  rfl

/-- **Eq. (27)** (`eq:singleton-reciprocal-moments`, Section 5.2.1): exact moments and expected
costs of the singleton reciprocal estimator `RecipEst({b}, b)`, obtained from **Lemma 5.4**
(`lem:reciprocal-correctness`). -/
theorem singletonRecipPMF_moments (Φ : CSPFormula V Q C) (b : C) (hp : Φ.violProb b < 1) :
    CostedMomentsEq (singletonRecipPMF Φ b)
      (1 - Φ.violProb b)⁻¹
      ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2)
      (1 - Φ.violProb b)⁻¹
      (2 / (1 - Φ.violProb b)) := by
  have hm := singletonViolPMF_moments Φ b
  have hnz := singletonViolPMF_nonzeroProb Φ b
  have hp0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
  have hrec := recipSeriesPMF_correctness (singletonViolPMF Φ b) hm.finite
    (by rw [hm.mean]; exact hp0) (by rw [hm.mean]; exact hp)
    (by rw [hm.secondMoment]; exact hp) (by rw [hnz]; exact hp)
  refine ⟨hrec.finite, ?_, ?_, ?_, ?_⟩
  · rw [singletonRecipPMF, hrec.mean, hm.mean]
  · rw [singletonRecipPMF, hrec.secondMoment, hm.mean, hm.secondMoment]; ring
  · rw [singletonRecipPMF, hrec.expQueries, hm.expQueries, hnz]; ring
  · rw [singletonRecipPMF, hrec.expSteps, hm.expSteps, hnz]; ring

end SingletonEst

/-! ### 2. Scaling and Finite-Support `costBind` Moment Decomposition -/

section CostBindMoments

/-- Exact moments and expected costs of scaling a `CostedPMF ℝ` by a constant `c` via
`costMap dt (fun x => c * x) μ`. -/
lemma costMap_scale_moments (dt : ℕ) (c : ℝ) {μ : CostedPMF ℝ} (hfin : HasFiniteMoments μ) :
    CostedMomentsEq (costMap dt (fun x => c * x) μ)
      (c * pmfMean μ)
      (c ^ 2 * pmfSecondMoment μ)
      (pmfExpQueries μ)
      (pmfExpSteps μ + (dt : ℝ)) := by
  let g : CostedOutcome ℝ → CostedOutcome ℝ := fun z => ⟨c * z.val, z.queries, z.steps + dt⟩
  have hdef : costMap dt (fun x => c * x) μ = μ.map g := rfl
  have hsq_in : Summable (fun z : CostedOutcome ℝ => (μ z).toReal * (c * z.val) ^ 2) :=
    (hfin.summable_sq.mul_left (c ^ 2)).congr fun z => by ring
  have hsq := pmfExp_map_nonneg μ g (f := fun z => z.val ^ 2) (fun _ => sq_nonneg _) hsq_in
  have habs_in : Summable (fun z : CostedOutcome ℝ => (μ z).toReal * |c * z.val|) :=
    (hfin.summable_abs.mul_left |c|).congr fun z => by rw [abs_mul]; ring
  have hval := pmfExp_map_of_abs μ g (f := fun z => z.val) habs_in
  have hq := costMap_queries dt (fun x => c * x) hfin.summable_queries
  have ht := costMap_steps dt (fun x => c * x) hfin.summable_steps
  refine ⟨⟨hdef ▸ hsq.1, hq.1, ht.1⟩, ?_, ?_, hq.2, ht.2⟩
  · rw [pmfMean_def, hdef, hval.2]
    have hcongr : ∀ z : CostedOutcome ℝ,
        ((fun w : CostedOutcome ℝ => w.val) ∘ g) z = c * z.val := fun _ => rfl
    rw [pmfExp_congr μ hcongr, pmfExp_mul_left, ← pmfMean_def]
  · rw [pmfSecondMoment_def, hdef, hsq.2]
    have hcongr : ∀ z : CostedOutcome ℝ,
        ((fun w : CostedOutcome ℝ => w.val ^ 2) ∘ g) z = c ^ 2 * z.val ^ 2 := fun z => by
      dsimp only [Function.comp_apply, g]; ring
    rw [pmfExp_congr μ hcongr, pmfExp_mul_left, ← pmfSecondMoment_def]

/-- Moment, expected-cost, and nonzero-probability decomposition for `costBind μ K`. -/
structure CostBindMomentsSpec {α : Type*} (μ : CostedPMF α) (K : α → CostedPMF ℝ) : Prop where
  /-- Finite second moment and finite expected oracle/time costs. -/
  finite : HasFiniteMoments (costBind μ K)
  /-- Tower property for the mean. -/
  mean : pmfMean (costBind μ K) = pmfExp μ (fun s => pmfMean (K s.val))
  /-- Tower property for the second moment. -/
  secondMoment :
    pmfSecondMoment (costBind μ K) = pmfExp μ (fun s => pmfSecondMoment (K s.val))
  /-- Additivity of expected oracle queries. -/
  expQueries :
    pmfExpQueries (costBind μ K) =
      pmfExpQueries μ + pmfExp μ (fun s => pmfExpQueries (K s.val))
  /-- Additivity of expected time steps. -/
  expSteps :
    pmfExpSteps (costBind μ K) =
      pmfExpSteps μ + pmfExp μ (fun s => pmfExpSteps (K s.val))
  /-- Tower property for nonzero output probability. -/
  nonzeroProb :
    pmfNonzeroProb (costBind μ K) = pmfExp μ (fun s => pmfNonzeroProb (K s.val))

private lemma addCost_mean (dq dt : ℕ) {μ : CostedPMF ℝ} (hfin : HasFiniteMoments μ) :
    Summable (fun z => (addCost dq dt μ z).toReal * |z.val|) ∧
    pmfMean (addCost dq dt μ) = pmfMean μ := by
  have hm := pmfExp_map_of_abs μ
    (fun z => CostedOutcome.mk z.val (z.queries + dq) (z.steps + dt))
    (f := fun z => z.val) hfin.summable_abs
  refine ⟨hm.1, ?_⟩
  rw [pmfMean_def, addCost_def, hm.2, pmfMean_def]
  rfl

private lemma addCost_secondMoment (dq dt : ℕ) {μ : CostedPMF ℝ}
    (hfin : HasFiniteMoments μ) :
    Summable (fun z => (addCost dq dt μ z).toReal * z.val ^ 2) ∧
    pmfSecondMoment (addCost dq dt μ) = pmfSecondMoment μ := by
  have hm := pmfExp_map_nonneg μ
    (fun z => CostedOutcome.mk z.val (z.queries + dq) (z.steps + dt))
    (f := fun z => z.val ^ 2) (fun _ => sq_nonneg _) hfin.summable_sq
  refine ⟨hm.1, ?_⟩
  rw [pmfSecondMoment_def, addCost_def, hm.2, pmfSecondMoment_def]
  rfl

private lemma costBind_congr_support {α β : Type*} (μ : CostedPMF α)
    {K₁ K₂ : α → CostedPMF β} (h : ∀ s ∈ μ.support, K₁ s.val = K₂ s.val) :
    costBind μ K₁ = costBind μ K₂ := by
  ext z
  rw [costBind_def, costBind_def, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  by_cases hs : s ∈ μ.support
  · rw [h s hs]
  · rw [PMF.mem_support_iff, not_not] at hs
    simp only [hs, zero_mul]

private lemma costBind_finite_moments_total {α : Type*} (μ : CostedPMF α)
    (hsupp : μ.support.Finite) (K : α → CostedPMF ℝ)
    (hK : ∀ a, HasFiniteMoments (K a)) :
    CostBindMomentsSpec μ K := by
  let f : CostedOutcome α → CostedPMF ℝ := fun s => addCost s.queries s.steps (K s.val)
  have hsq := pmfExp_bind_nonneg μ f (h := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    (fun s => (addCost_secondMoment s.queries s.steps (hK s.val)).1)
    (pmf_summable_of_finite_support hsupp _)
  have hval := pmfExp_bind_of_abs μ f (h := fun z => z.val)
    (fun s => (addCost_mean s.queries s.steps (hK s.val)).1)
    (pmf_summable_of_finite_support hsupp _)
  have hq := costBind_queries μ K (pmf_summable_of_finite_support hsupp _)
    (fun a => (hK a).summable_queries) (pmf_summable_of_finite_support hsupp _)
  have ht := costBind_steps μ K (pmf_summable_of_finite_support hsupp _)
    (fun a => (hK a).summable_steps) (pmf_summable_of_finite_support hsupp _)
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, hq.2, ht.2, ?_⟩
  · rw [pmfMean_def, costBind_def, hval.2]
    exact pmfExp_congr μ fun s => (addCost_mean s.queries s.steps (hK s.val)).2
  · rw [pmfSecondMoment_def, costBind_def, hsq.2]
    exact pmfExp_congr μ fun s => (addCost_secondMoment s.queries s.steps (hK s.val)).2
  · rw [pmfNonzeroProb_def, pmfProb_costBind μ K (fun x : ℝ => x ≠ 0)]
    exact pmfExp_congr μ fun _ => (pmfNonzeroProb_def _).symm

/-- Moment, expected-cost, and nonzero-probability decomposition for `costBind μ K`
when `μ` has finite support. -/
theorem costBind_finite_moments {α : Type*} (μ : CostedPMF α) (hsupp : μ.support.Finite)
    (K : α → CostedPMF ℝ) (hK : ∀ s ∈ μ.support, HasFiniteMoments (K s.val)) :
    CostBindMomentsSpec μ K := by
  classical
  let K' : α → CostedPMF ℝ := fun a =>
    if ∃ s ∈ μ.support, s.val = a then K a else costPure 0
  have hagree : ∀ s ∈ μ.support, K s.val = K' s.val := fun s hs => by
    have hex : ∃ s' ∈ μ.support, s'.val = s.val := ⟨s, hs, rfl⟩
    simp only [K', hex, ↓reduceIte]
  have hK' : ∀ a, HasFiniteMoments (K' a) := fun a => by
    by_cases hex : ∃ s ∈ μ.support, s.val = a
    · rcases hex with ⟨s, hs, rfl⟩
      rw [← hagree s hs]
      exact hK s hs
    · simp only [K', hex, ↓reduceIte]
      exact (costPure_moments 0).finite
  have hbind_eq : costBind μ K = costBind μ K' := costBind_congr_support μ hagree
  have hspec := costBind_finite_moments_total μ hsupp K' hK'
  refine ⟨hbind_eq.symm ▸ hspec.finite, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbind_eq, hspec.mean]
    exact pmfExp_congr_support μ fun s hs => by rw [hagree s hs]
  · rw [hbind_eq, hspec.secondMoment]
    exact pmfExp_congr_support μ fun s hs => by rw [hagree s hs]
  · rw [hbind_eq, hspec.expQueries]
    congr 1
    exact pmfExp_congr_support μ fun s hs => by rw [hagree s hs]
  · rw [hbind_eq, hspec.expSteps]
    congr 1
    exact pmfExp_congr_support μ fun s hs => by rw [hagree s hs]
  · rw [hbind_eq, hspec.nonzeroProb]
    exact pmfExp_congr_support μ fun s hs => by rw [hagree s hs]

end CostBindMoments

/-! ### 3. Algorithm 2 (`RandMargEst`) and Stage-1 Support Lemmas -/

section RandMargEstAlgo

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- **Algorithm 2 (`Alg:random-marginal-estimate`, `RandMargEst`)** (Section 5.2): recursive
randomized estimator `R̂_{𝒞, c₀}` of the marginal violation probability `r_{𝒞, c₀}`, defined by
strong recursion on `𝒞.card`. -/
@[expose] noncomputable def randMargEstPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    CostedPMF ℝ :=
  if _hc₀ : c₀ ∈ 𝒞 then
    costBind (selectTreePMF Φ 𝒞 c₀) fun opt =>
      match opt with
      | none => costPure 0
      | some T =>
        if _hT : T ∈ Φ.twoTrees 𝒞 c₀ then
          let sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
          let Rlist : List C := (canonicalRejected Φ 𝒞 c₀ T).sort (· ≤ ·)
          let Dlist : List C := nbrTwoList Φ 𝒞 c₀ T
          let recR : CostedPMF ℝ := costProdList 1 (Rlist.map (singletonRecipPMF Φ))
          let recD : CostedPMF ℝ :=
            costProdList 1 ((List.finRange Dlist.length).map fun i =>
              recipSeriesPMF (randMargEstPMF Φ
                (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2)))
          costMap 1 (fun x => sgn * x) (costMul 1 recR recD)
        else
          costPure 0
  else
    costPure 0
termination_by 𝒞.card
decreasing_by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp _hT with ⟨hT_sub, hc₀T, _⟩
  exact nbrTwoPrefix_card_lt Φ hc₀T hT_sub (i.1 + 1)

/-- Stage-2 continuation for a selected $2$-tree `T ∈ Φ.twoTrees 𝒞 c₀` in **Algorithm 2**
(`Alg:random-marginal-estimate`, Lines 7–11): computes the signed product of singleton and
recursive reciprocal estimators. -/
@[expose] noncomputable def randMargEstTreePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : CostedPMF ℝ :=
  let sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
  let Rlist : List C := (canonicalRejected Φ 𝒞 c₀ T).sort (· ≤ ·)
  let Dlist : List C := nbrTwoList Φ 𝒞 c₀ T
  let recR : CostedPMF ℝ := costProdList 1 (Rlist.map (singletonRecipPMF Φ))
  let recD : CostedPMF ℝ :=
    costProdList 1 ((List.finRange Dlist.length).map fun i =>
      recipSeriesPMF (randMargEstPMF Φ
        (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2)))
  costMap 1 (fun x => sgn * x) (costMul 1 recR recD)

/-- Full Stage-2 continuation of **Algorithm 2** (`Alg:random-marginal-estimate`) given the
Stage-1 tree-selection output. -/
@[expose] noncomputable def randMargEstCont (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (opt : Option (Finset C)) : CostedPMF ℝ :=
  match opt with
  | none => costPure 0
  | some T => if T ∈ Φ.twoTrees 𝒞 c₀ then randMargEstTreePMF Φ 𝒞 c₀ T else costPure 0

/-- Unfolding equation expressing `randMargEstPMF Φ 𝒞 c₀` as Stage 1 composed with
`randMargEstCont Φ 𝒞 c₀`. -/
lemma randMargEstPMF_eq_costBind (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) :
    randMargEstPMF Φ 𝒞 c₀ = costBind (selectTreePMF Φ 𝒞 c₀) (randMargEstCont Φ 𝒞 c₀) := by
  rw [randMargEstPMF]
  simp only [hc₀, ↓reduceDIte]
  congr 1

/-- The Stage-1 tree-selection distribution `selectTreePMF Φ 𝒞 c₀` has finite support. -/
lemma selectTreePMF_support_finite (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    (selectTreePMF Φ 𝒞 c₀).support.Finite := by
  have hsub : (selectTreePMF Φ 𝒞 c₀).support ⊆ Set.range (selectTreeOutcome Φ 𝒞 c₀) := by
    intro s hs
    rcases (PMF.mem_support_map_iff _ _ _).mp hs with ⟨ω, _, rfl⟩
    exact ⟨ω, rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Every `some T` outcome in the support of `selectTreePMF Φ 𝒞 c₀` satisfies
`T ∈ Φ.twoTrees 𝒞 c₀`. -/
lemma selectTreePMF_support_some_mem (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) {s : CostedOutcome (Option (Finset C))}
    (hs : s ∈ (selectTreePMF Φ 𝒞 c₀).support) {T : Finset C} (hT : s.val = some T) :
    T ∈ Φ.twoTrees 𝒞 c₀ := by
  obtain ⟨ω, _, hω⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  rw [← hω] at hT
  dsimp only [selectTreeOutcome] at hT
  by_cases h1 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.localAssign
  · simp only [h1, ↓reduceIte] at hT
    split_ifs at hT with h2
    injection hT with hTeq
    subst hTeq
    exact canonicalTree_mem_twoTrees Φ hc₀ h1
  · simp only [h1, ↓reduceIte] at hT
    cases hT

/-- Collapse an expectation over `selectTreePMF Φ 𝒞 c₀` of a function vanishing at `none`
into a finite sum over `T ∈ Φ.twoTrees 𝒞 c₀`. -/
lemma pmfExp_selectTreePMF_eq_sum_twoTrees (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (g : Finset C → ℝ) :
    pmfExp (selectTreePMF Φ 𝒞 c₀)
      (fun s => match s.val with | none => 0 | some T => g T) =
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.val = some T) * g T := by
  classical
  set μ := selectTreePMF Φ 𝒞 c₀
  have hsupp_fin : μ.support.Finite := selectTreePMF_support_finite Φ 𝒞 c₀
  have hpart : ∀ s : CostedOutcome (Option (Finset C)),
      (μ s).toReal * (match s.val with | none => 0 | some T => g T) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ((μ s).toReal * (if s.val = some T then (1 : ℝ) else 0)) * g T := by
    intro s
    by_cases hs : s ∈ μ.support
    · cases h1 : s.val with
      | none => simp
      | some T₀ =>
        have hT₀ : T₀ ∈ Φ.twoTrees 𝒞 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
        rw [Finset.sum_eq_single T₀]
        · simp
        · intro T _ hne; simp [hne.symm]
        · intro h; exact absurd hT₀ h
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  rw [pmfExp_def]
  simp_rw [hpart]
  have hsumm : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      Summable (fun s => ((μ s).toReal * (if s.val = some T then (1 : ℝ) else 0)) * g T) :=
    fun T _ => (pmf_summable_of_finite_support hsupp_fin _).congr fun _ => (mul_assoc _ _ _).symm
  rw [Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [tsum_mul_right, pmfProb_eq_pmfExp, pmfExp_def]

/-! ### 4. Numerical Constants for Lemma 5.6 -/

private lemma countingLLL_p_mul_sq_lt {p : ℝ} {D : ℕ} (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    p * ((D : ℝ) + 1) ^ 2 < 1 / 10 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hcond : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := hLLL
  have hΓ_ge : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

private lemma countingLLL_p_lt_inv_40 {p : ℝ} {D : ℕ} (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    p < 1 / 40 := by
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hpΓ := countingLLL_p_mul_sq_lt hD hLLL
  nlinarith

private lemma neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [ne_of_gt hpos]; ring
  linarith

private lemma randMargEst_log_B_le {p : ℝ} (hp0 : 0 < p) (hp_lt : p < 1 / 40) :
    Real.log ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) ≤ p * (2.48 + 3.25) := by
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have h1m3p : 0 < 1 - 3 * p := by linarith
  have hsplit : Real.log ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) =
      Real.log (1 + 1.2 * p) - Real.log (1 - 1.2 * p) - Real.log (1 - 3 * p) := by
    rw [Real.log_div (by linarith) (by positivity),
      Real.log_mul (ne_of_gt h1m12p) (ne_of_gt h1m3p)]
    ring
  have ha : Real.log (1 + 1.2 * p) ≤ 1.2 * p := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1.2 * p)]
  have hb : -Real.log (1 - 1.2 * p) ≤ (1.2 * p) / (1 - 1.2 * p) :=
    neg_log_one_sub_le (by linarith)
  have hc : -Real.log (1 - 3 * p) ≤ (3 * p) / (1 - 3 * p) :=
    neg_log_one_sub_le (by linarith)
  have hb2 : (1.2 * p) / (1 - 1.2 * p) ≤ 1.28 * p := by
    rw [div_le_iff₀ h1m12p]; nlinarith
  have hc2 : (3 * p) / (1 - 3 * p) ≤ 3.25 * p := by
    rw [div_le_iff₀ h1m3p]; nlinarith
  linarith

/-- Key exponential comparison `H ≤ 3 * exp(-3 p D^2)` in the proof of **Lemma 5.6**
(`lem:random-marginal-estimate-correctness`) under **Condition 1.1**. -/
private lemma randMargEst_H_le {p : ℝ} {D : ℕ} (hp0 : 0 < p) (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    let B : ℝ := (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))
    let H : ℝ := B ^ ((D + 1) ^ 2) * ((1 + p) / (1 - p)) ^ (D ^ 2)
    H ≤ 3 * Real.exp (-3 * p * (D : ℝ) ^ 2) := by
  intro B H
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hcond : 4 * Real.exp 1 * p * Γ ≤ 1 := hLLL
  have hpΓ_lt1 : p * Γ < 1 / 10.87 := by nlinarith
  have hp_lt : p < 1 / 40 := countingLLL_p_lt_inv_40 hD hLLL
  have hD2_le : (D : ℝ) ^ 2 ≤ Γ := by
    have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    dsimp only [Γ]; nlinarith
  have h1mp : 0 < 1 - p := by linarith
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have h1m3p : 0 < 1 - 3 * p := by linarith
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hHpos : 0 < H := by dsimp only [H]; positivity
  have hlogB : Real.log B ≤ p * (2.48 + 3.25) := randMargEst_log_B_le hp0 hp_lt
  have hlogR : Real.log ((1 + p) / (1 - p)) ≤ p * 2.06 := by
    rw [Real.log_div (by linarith) (ne_of_gt h1mp)]
    have ha : Real.log (1 + p) ≤ p := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + p)]
    have hb : -Real.log (1 - p) ≤ p / (1 - p) := neg_log_one_sub_le (by linarith)
    have hb2 : p / (1 - p) ≤ 1.06 * p := by rw [div_le_iff₀ h1mp]; nlinarith
    linarith
  have hlogH : Real.log H + 3 * p * (D : ℝ) ^ 2 < 1 := by
    have hlogH_eq : Real.log H =
        Γ * Real.log B + (D : ℝ) ^ 2 * Real.log ((1 + p) / (1 - p)) := by
      dsimp only [H, Γ]
      rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hBpos)) (pow_ne_zero _ (by positivity)),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlogH_eq]
    have h1 : Γ * Real.log B ≤ Γ * (p * (2.48 + 3.25)) :=
      mul_le_mul_of_nonneg_left hlogB (sq_nonneg _)
    have h2 : (D : ℝ) ^ 2 * Real.log ((1 + p) / (1 - p)) ≤ (D : ℝ) ^ 2 * (p * 2.06) :=
      mul_le_mul_of_nonneg_left hlogR (sq_nonneg _)
    have h3 : (D : ℝ) ^ 2 * (p * (2.06 + 3)) ≤ Γ * (p * (2.06 + 3)) :=
      mul_le_mul_of_nonneg_right hD2_le (by linarith)
    nlinarith
  have hexp : H * Real.exp (3 * p * (D : ℝ) ^ 2) < 3 := by
    have h1 := Real.exp_lt_exp.mpr hlogH
    rw [Real.exp_add, Real.exp_log hHpos] at h1
    linarith
  have h2 := mul_le_mul_of_nonneg_right hexp.le (Real.exp_pos (-3 * p * (D : ℝ) ^ 2)).le
  have hcancel : Real.exp (3 * p * (D : ℝ) ^ 2) * Real.exp (-3 * p * (D : ℝ) ^ 2) = 1 := by
    rw [← Real.exp_add, show 3 * p * (D : ℝ) ^ 2 + -3 * p * (D : ℝ) ^ 2 = 0 by ring, Real.exp_zero]
  nlinarith [mul_assoc H (Real.exp (3 * p * (D : ℝ) ^ 2)) (Real.exp (-3 * p * (D : ℝ) ^ 2))]

/-! ### 5. Lemma 5.6 (`lem:random-marginal-estimate-correctness`) -/

/-- Correctness, second-moment, and nonzero-probability guarantees for **Algorithm 2**
(`Alg:random-marginal-estimate`, `randMargEstPMF Φ 𝒟 c₀`) from **Lemma 5.6**
(`lem:random-marginal-estimate-correctness`, Eq. 30). -/
structure RandMargEstSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) : Prop where
  /-- Finite second moment and finite expected oracle/time costs. -/
  finite : HasFiniteMoments (randMargEstPMF Φ 𝒟 c₀)
  /-- Unbiasedness: `E[R̂_{𝒟, c₀}] = r_{𝒟, c₀}`. -/
  mean : pmfMean (randMargEstPMF Φ 𝒟 c₀) = Φ.marginalViolProb 𝒟 c₀
  /-- Second-moment bound: `E[R̂_{𝒟, c₀}^2] ≤ 3 p_{c₀}`. -/
  secondMoment_le : pmfSecondMoment (randMargEstPMF Φ 𝒟 c₀) ≤ 3 * Φ.violProb c₀
  /-- Nonzero output probability bound: `Pr[R̂_{𝒟, c₀} ≠ 0] ≤ p_{c₀}`. -/
  nonzeroProb_le : pmfNonzeroProb (randMargEstPMF Φ 𝒟 c₀) ≤ Φ.violProb c₀

private structure RecipFactorSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (d : C)
    (p : ℝ) : Prop where
  finite : HasFiniteMoments (recipSeriesPMF (randMargEstPMF Φ 𝒟 d))
  mean : pmfMean (recipSeriesPMF (randMargEstPMF Φ 𝒟 d)) = (1 - Φ.marginalViolProb 𝒟 d)⁻¹
  secondMoment_le :
    pmfSecondMoment (recipSeriesPMF (randMargEstPMF Φ 𝒟 d)) ≤
      (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))

private structure TreeContSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (p : ℝ)
    (T : Finset C) : Prop where
  finite : HasFiniteMoments (randMargEstTreePMF Φ 𝒟 c₀ T)
  mean :
    pmfMean (randMargEstTreePMF Φ 𝒟 c₀ T) =
      (-1 : ℝ) ^ (T.card - 1) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)⁻¹) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹)
  secondMoment_le :
    pmfSecondMoment (randMargEstTreePMF Φ 𝒟 c₀ T) ≤
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) *
        ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) ^ (nbrTwoList Φ 𝒟 c₀ T).length

private lemma list_prod_map_sort {α : Type*} [LinearOrder α] (S : Finset α) (f : α → ℝ) :
    ((S.sort (· ≤ ·)).map f).prod = ∏ a ∈ S, f a := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

private lemma recip_factor_spec (Φ : CSPFormula V Q C) {𝒟 : Finset C} {d : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hd : d ∈ 𝒟)
    (hSpec : RandMargEstSpec Φ 𝒟 d) :
    RecipFactorSpec Φ 𝒟 d p := by
  have hp_lt : p < 1 / 40 := countingLLL_p_lt_inv_40 hD hLLL.lll
  have hmb := Φ.marginalViolProb_bounds hLLL hd
  have hp_d : Φ.violProb d ≤ p := hLLL.violProb_le d hd
  have hM_le : pmfSecondMoment (randMargEstPMF Φ 𝒟 d) ≤ 3 * p :=
    hSpec.secondMoment_le.trans (by linarith)
  have hrec := recipSeriesPMF_correctness (randMargEstPMF Φ 𝒟 d) hSpec.finite
    (by rw [hSpec.mean]; exact hmb.1)
    (by rw [hSpec.mean]; linarith [hmb.2])
    (hM_le.trans_lt (by linarith))
    ((hSpec.nonzeroProb_le.trans hp_d).trans_lt (by linarith))
  refine ⟨hrec.finite, by rw [hrec.mean, hSpec.mean], ?_⟩
  rw [hrec.secondMoment, hSpec.mean]
  have hden_pos : 0 < (1 - 1.2 * p) * (1 - 3 * p) :=
    mul_pos (by linarith) (by linarith)
  have hden_le : (1 - 1.2 * p) * (1 - 3 * p) ≤
      (1 - Φ.marginalViolProb 𝒟 d) * (1 - pmfSecondMoment (randMargEstPMF Φ 𝒟 d)) :=
    mul_le_mul (by linarith [hmb.2]) (by linarith) (by linarith) (by linarith)
  calc (1 + Φ.marginalViolProb 𝒟 d) /
        ((1 - Φ.marginalViolProb 𝒟 d) * (1 - pmfSecondMoment (randMargEstPMF Φ 𝒟 d)))
      ≤ (1 + 1.2 * p) /
        ((1 - Φ.marginalViolProb 𝒟 d) * (1 - pmfSecondMoment (randMargEstPMF Φ 𝒟 d))) :=
        div_le_div_of_nonneg_right (by linarith [hmb.2]) (hden_pos.le.trans hden_le)
    _ ≤ (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p)) :=
        div_le_div_of_nonneg_left (by linarith [hLLL.p_nonneg]) hden_pos hden_le

private lemma randMargEstTreePMF_spec (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hSub : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      RandMargEstSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) :
    TreeContSpec Φ 𝒟 c₀ p T := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  set R := canonicalRejected Φ 𝒟 c₀ T
  set Rlist := R.sort (· ≤ ·)
  set Dlist := nbrTwoList Φ 𝒟 c₀ T
  have hp_lt1 : p < 1 := by linarith [countingLLL_p_lt_inv_40 hD hLLL.lll]
  have hR_sub : R ⊆ 𝒟 := (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  have hR_mom : ∀ b ∈ Rlist,
      CostedMomentsEq (singletonRecipPMF Φ b) (1 - Φ.violProb b)⁻¹
        ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) (1 - Φ.violProb b)⁻¹
        (2 / (1 - Φ.violProb b)) := fun b hb =>
    singletonRecipPMF_moments Φ b
      ((hLLL.violProb_le b (hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb))).trans_lt hp_lt1)
  have hrecR := costProdList_moments 1 (Rlist.map (singletonRecipPMF Φ)) fun μ hμ => by
    rcases List.mem_map.mp hμ with ⟨b, hb, rfl⟩
    exact (hR_mom b hb).finite
  let Drec : Fin Dlist.length → CostedPMF ℝ := fun i =>
    recipSeriesPMF (randMargEstPMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))
  have hD_each : ∀ i : Fin Dlist.length,
      RecipFactorSpec Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2) p := fun i => by
    have hsub_i : nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1) ⊆ 𝒟 :=
      (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
    exact recip_factor_spec Φ (hLLL.mono hsub_i) hD
      (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i) (hSub i)
  have hrecD := costProdList_moments 1 ((List.finRange Dlist.length).map Drec) fun μ hμ => by
    rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩
    exact (hD_each i).finite
  have hmul := costMul_moments 1 hrecR.finite hrecD.finite
  set sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hscale := costMap_scale_moments 1 sgn hmul.finite
  refine ⟨hscale.finite, ?_, ?_⟩
  · have hmapR : Rlist.map (pmfMean ∘ singletonRecipPMF Φ) =
        Rlist.map (fun b => (1 - Φ.violProb b)⁻¹) :=
      List.map_congr_left fun b hb => (hR_mom b hb).mean
    have hmapD : (List.finRange Dlist.length).map (pmfMean ∘ Drec) =
        (List.finRange Dlist.length).map (fun i =>
          ((1 : ℝ) - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))⁻¹) :=
      List.map_congr_left fun i _ => (hD_each i).mean
    rw [randMargEstTreePMF, hscale.mean, hmul.mean, hrecR.mean, hrecD.mean,
      List.map_map, List.map_map, hmapR, hmapD,
      list_prod_map_sort R, ← Fin.prod_univ_def, mul_assoc]
  · have hmapR : Rlist.map (pmfSecondMoment ∘ singletonRecipPMF Φ) =
        Rlist.map (fun b => (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) :=
      List.map_congr_left fun b hb => (hR_mom b hb).secondMoment
    rw [randMargEstTreePMF, hscale.secondMoment, hsgn_sq, one_mul, hmul.secondMoment,
      hrecR.secondMoment, hrecD.secondMoment, List.map_map, List.map_map, hmapR,
      list_prod_map_sort R, ← Fin.prod_univ_def]
    have hprodD_le : ∏ i : Fin Dlist.length, pmfSecondMoment (Drec i) ≤
        ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) ^ Dlist.length := by
      calc ∏ i : Fin Dlist.length, pmfSecondMoment (Drec i)
          ≤ ∏ _i : Fin Dlist.length, ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) :=
            Finset.prod_le_prod₀ (fun i _ => pmfExp_nonneg _ fun _ => sq_nonneg _)
              (fun i _ => (hD_each i).secondMoment_le)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hprodD_le (Finset.prod_nonneg fun b _ => by
      have hp0b : 0 ≤ Φ.violProb b := uniformProb_nonneg _
      positivity)

private lemma randMargEstCont_unbiased (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hTree : ∀ T ∈ Φ.twoTrees 𝒟 c₀, TreeContSpec Φ 𝒟 c₀ p T) :
    pmfExp (selectTreePMF Φ 𝒟 c₀) (fun s => pmfMean (randMargEstCont Φ 𝒟 c₀ s.val)) =
      Φ.marginalViolProb 𝒟 c₀ := by
  have hp_lt1 : p < 1 := by linarith [countingLLL_p_lt_inv_40 hD hLLL.lll]
  have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono hℰ)
  have hmatch : ∀ s ∈ (selectTreePMF Φ 𝒟 c₀).support,
      pmfMean (randMargEstCont Φ 𝒟 c₀ s.val) =
      match s.val with | none => 0 | some T => pmfMean (randMargEstTreePMF Φ 𝒟 c₀ T) := by
    intro s hs
    cases h1 : s.val with
    | none => exact (costPure_moments 0).mean
    | some T =>
      have hT : T ∈ Φ.twoTrees 𝒟 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
      simp only [randMargEstCont, hT, ↓reduceIte]
  rw [pmfExp_congr_support _ hmatch, pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc₀,
    twoTree_expansion_alternate Φ hc₀ hpos_D]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [selectTreePMF_prob_some Φ hT, (hTree T hT).mean]
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
    (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  have hcancel :
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun b hb => mul_inv_cancel₀ ?_
    have := (hLLL.violProb_le b (hR_sub hb)).trans_lt hp_lt1
    linarith
  calc (uniformProb (treeEvent Φ 𝒟 c₀ T) *
          ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
        ((-1 : ℝ) ^ (T.card - 1) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)⁻¹) *
          ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹)
      = (-1 : ℝ) ^ (T.card - 1) * uniformProb (treeEvent Φ 𝒟 c₀ T) *
          ((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
            (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)⁻¹)) *
          ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ := by ring
    _ = _ := by rw [hcancel, mul_one]

omit [Fintype C] in
private lemma treeEvent_prob_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ Φ.violProb c₀ * p ^ (T.card - 1) := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, hT_tree⟩
  have hle1 : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ uniformProb (Φ.allViolSet T) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by positivity)
  rw [uniformProb_allViolSet_of_indep Φ hT_sub hT_tree.indep,
    ← Finset.mul_prod_erase T _ hc₀T] at hle1
  have hrest : ∏ c ∈ T.erase c₀, Φ.violProb c ≤ p ^ (T.card - 1) := by
    calc ∏ c ∈ T.erase c₀, Φ.violProb c
        ≤ ∏ _c ∈ T.erase c₀, p :=
          Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
            (fun c hc => hLLL.violProb_le c (hT_sub (Finset.mem_of_mem_erase hc)))
      _ = p ^ (T.erase c₀).card := Finset.prod_const _
      _ = p ^ (T.card - 1) := by rw [Finset.card_erase_of_mem hc₀T]
  exact hle1.trans (mul_le_mul_of_nonneg_left hrest (uniformProb_nonneg _))

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] in
private lemma rejected_secondMoment_prod_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) ≤
    ((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hp_lt1 : p < 1 := by linarith [countingLLL_p_lt_inv_40 hD hLLL.lll]
  have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
    (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  have hRfac_ge1 : 1 ≤ (1 + p) / (1 - p) := by
    rw [one_le_div (by linarith)]; linarith [hLLL.p_nonneg]
  rw [← Finset.prod_mul_distrib]
  have heach : ∀ b ∈ canonicalRejected Φ 𝒟 c₀ T,
      (1 - Φ.violProb b) * ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) ≤
        (1 + p) / (1 - p) := by
    intro b hb
    have hpb : Φ.violProb b ≤ p := hLLL.violProb_le b (hR_sub hb)
    have hne : 1 - Φ.violProb b ≠ 0 := by linarith
    have heq : (1 - Φ.violProb b) * ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) =
        (1 + Φ.violProb b) / (1 - Φ.violProb b) := by field_simp [hne]
    rw [heq, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [uniformProb_nonneg (Φ.violSet b)]
  calc ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T,
        (1 - Φ.violProb b) * ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2)
      ≤ ∏ _b ∈ canonicalRejected Φ 𝒟 c₀ T, ((1 + p) / (1 - p)) :=
        Finset.prod_le_prod₀ (fun b hb => by
          have hlt : Φ.violProb b < 1 := (hLLL.violProb_le b (hR_sub hb)).trans_lt hp_lt1
          have hnn : 0 ≤ Φ.violProb b := uniformProb_nonneg _
          have h1mb : 0 ≤ 1 - Φ.violProb b := by linarith
          positivity) heach
    _ = ((1 + p) / (1 - p)) ^ (canonicalRejected Φ 𝒟 c₀ T).card := Finset.prod_const _
    _ ≤ ((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) :=
        pow_le_pow_right₀ hRfac_ge1 (card_canonicalRejected_le Φ hLLL.depDeg_le hT)

private lemma tree_secondMoment_term_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) (hTree : TreeContSpec Φ 𝒟 c₀ p T) :
    let B : ℝ := (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))
    let H : ℝ := B ^ ((D + 1) ^ 2) * ((1 + p) / (1 - p)) ^ (D ^ 2)
    pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) *
      pmfSecondMoment (randMargEstTreePMF Φ 𝒟 c₀ T) ≤
    Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card := by
  intro B H
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hp0 : 0 ≤ p := hLLL.p_nonneg
  have hp_lt : p < 1 / 40 := countingLLL_p_lt_inv_40 hD hLLL.lll
  have hp_lt1 : p < 1 := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hB_pos : 0 < B := div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
    (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]; rw [one_le_div (mul_pos (by linarith) (by linarith))]; nlinarith
  have h1mb_nn : ∀ b ∈ canonicalRejected Φ 𝒟 c₀ T, 0 ≤ 1 - Φ.violProb b := fun b hb => by
    have hlt := (hLLL.violProb_le b (hR_sub hb)).trans_lt hp_lt1
    linarith
  have hprob_nn : 0 ≤ uniformProb (treeEvent Φ 𝒟 c₀ T) *
      ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) :=
    mul_nonneg (uniformProb_nonneg _) (Finset.prod_nonneg h1mb_nn)
  have hRprod := rejected_secondMoment_prod_le Φ hLLL hD hT
  have hBpow : B ^ (nbrTwoList Φ 𝒟 c₀ T).length ≤ B ^ ((D + 1) ^ 2 * T.card) :=
    pow_le_pow_right₀ hB_ge1 (nbrTwoList_length_le Φ hLLL.depDeg_le hT)
  have hHpow : B ^ ((D + 1) ^ 2 * T.card) * ((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) =
      H ^ T.card := by
    dsimp only [H]; rw [mul_pow, ← pow_mul, ← pow_mul]
  have hE_le := treeEvent_prob_le Φ hLLL hT
  have h1m_nn : 0 ≤ (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) :=
    mul_nonneg (Finset.prod_nonneg h1mb_nn)
      (Finset.prod_nonneg fun b _ => by
        have : 0 ≤ Φ.violProb b := uniformProb_nonneg _; positivity)
  rw [selectTreePMF_prob_some Φ hT]
  calc (uniformProb (treeEvent Φ 𝒟 c₀ T) *
          ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
        pmfSecondMoment (randMargEstTreePMF Φ 𝒟 c₀ T)
      ≤ (uniformProb (treeEvent Φ 𝒟 c₀ T) *
          ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
        ((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) *
          B ^ (nbrTwoList Φ 𝒟 c₀ T).length) :=
        mul_le_mul_of_nonneg_left hTree.secondMoment_le hprob_nn
    _ = uniformProb (treeEvent Φ 𝒟 c₀ T) *
        (((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
          ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) *
          B ^ (nbrTwoList Φ 𝒟 c₀ T).length) := by ring
    _ ≤ (Φ.violProb c₀ * p ^ (T.card - 1)) *
        (((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) * B ^ ((D + 1) ^ 2 * T.card)) :=
        mul_le_mul hE_le (mul_le_mul hRprod hBpow (by positivity) (by positivity))
          (mul_nonneg h1m_nn (by positivity)) (mul_nonneg (uniformProb_nonneg _) (pow_nonneg hp0 _))
    _ = Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card := by
        rw [mul_comm (((1 + p) / (1 - p)) ^ _), hHpow, mul_assoc]

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] [LinearOrder C] in
/-- **Eq. (32)** (`eq:single-tree-tree-sum`): group the tree sum by size `t = |T|`, apply
**Lemma 5.5** (`lem:rooted-tree-coefficients`), and bound the resulting series by `3 p_{c₀}`
via Lagrange inversion. -/
private lemma sum_twoTrees_secondMoment_le [Finite C] (Φ : CSPFormula V Q C) {𝒟 : Finset C}
    {c₀ : C} {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hp_pos : 0 < p) :
    let B : ℝ := (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))
    let H : ℝ := B ^ ((D + 1) ^ 2) * ((1 + p) / (1 - p)) ^ (D ^ 2)
    ∑ T ∈ Φ.twoTrees 𝒟 c₀, Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card ≤
      3 * Φ.violProb c₀ := by
  intro B H
  have hp_lt : p < 1 / 40 := countingLLL_p_lt_inv_40 hD hLLL.lll
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h3pD2_lt : 3 * p * (D : ℝ) ^ 2 < 1 := by
    have hpΓ := countingLLL_p_mul_sq_lt hD hLLL.lll
    nlinarith
  have hH_le : H ≤ 3 * Real.exp (-3 * p * (D : ℝ) ^ 2) := randMargEst_H_le hp_pos hD hLLL.lll
  have hH_pos : 0 < H := by
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < 1 - 1.2 * p := by linarith
    have h3 : 0 < 1 - 3 * p := by linarith
    dsimp only [H, B]; positivity
  have hpD2_pos : 0 < p * (D : ℝ) ^ 2 := by positivity
  have hfiber : ∑ T ∈ Φ.twoTrees 𝒟 c₀, Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card =
      ∑ t ∈ Finset.Icc 1 𝒟.card,
        (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
          (Φ.violProb c₀ * p ^ (t - 1) * H ^ t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒟.card)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
        Finset.sum_const, nsmul_eq_mul]
    · intro T hT
      rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨c₀, hc₀T⟩, Finset.card_le_card hT_sub⟩
  have hseries : ∑ t ∈ Finset.Icc 1 𝒟.card,
        (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
          (Φ.violProb c₀ * p ^ (t - 1) * H ^ t) ≤
      (Φ.violProb c₀ / (p * (D : ℝ) ^ 2)) *
        ∑ t ∈ Finset.Icc 1 𝒟.card, upsilon t * (p * (D : ℝ) ^ 2 * H) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hcnt := card_twoTrees_size_le_upsilon Φ hLLL.depDeg_le c₀ ht1
    have hpc0 : 0 ≤ Φ.violProb c₀ := uniformProb_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hcnt
      (mul_nonneg (mul_nonneg hpc0 (pow_nonneg hp_pos.le (t - 1))) (pow_nonneg hH_pos.le t))
    refine h1.trans_eq ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    simp only [Nat.add_sub_cancel, pow_succ, mul_pow]
    field_simp [ne_of_gt hpD2_pos]
  have hlag : ∑ t ∈ Finset.Icc 1 𝒟.card, upsilon t * (p * (D : ℝ) ^ 2 * H) ^ t ≤
      3 * p * (D : ℝ) ^ 2 := by
    have hz_le : p * (D : ℝ) ^ 2 * H ≤
        (3 * p * (D : ℝ) ^ 2) * Real.exp (-(3 * p * (D : ℝ) ^ 2)) := by
      have h4 := mul_le_mul_of_nonneg_left hH_le hpD2_pos.le
      rw [show -(3 * p * (D : ℝ) ^ 2) = -3 * p * (D : ℝ) ^ 2 by ring]
      linarith
    exact sum_upsilon_pow_le_of_le_mul_exp_neg (by positivity) h3pD2_lt
      (by positivity) hz_le 𝒟.card
  calc ∑ T ∈ Φ.twoTrees 𝒟 c₀, Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card
      ≤ (Φ.violProb c₀ / (p * (D : ℝ) ^ 2)) *
          ∑ t ∈ Finset.Icc 1 𝒟.card, upsilon t * (p * (D : ℝ) ^ 2 * H) ^ t :=
        hfiber.le.trans hseries
    _ ≤ (Φ.violProb c₀ / (p * (D : ℝ) ^ 2)) * (3 * p * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlag (div_nonneg (uniformProb_nonneg _) hpD2_pos.le)
    _ = 3 * Φ.violProb c₀ := by field_simp [ne_of_gt hpD2_pos]

private lemma randMargEstCont_secondMoment_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hTree : ∀ T ∈ Φ.twoTrees 𝒟 c₀, TreeContSpec Φ 𝒟 c₀ p T) :
    pmfExp (selectTreePMF Φ 𝒟 c₀) (fun s => pmfSecondMoment (randMargEstCont Φ 𝒟 c₀ s.val)) ≤
      3 * Φ.violProb c₀ := by
  have hmatch : ∀ s ∈ (selectTreePMF Φ 𝒟 c₀).support,
      pmfSecondMoment (randMargEstCont Φ 𝒟 c₀ s.val) =
      match s.val with | none => 0 | some T => pmfSecondMoment (randMargEstTreePMF Φ 𝒟 c₀ T) := by
    intro s hs
    cases h1 : s.val with
    | none =>
      rw [randMargEstCont, (costPure_moments 0).secondMoment]
      norm_num
    | some T =>
      have hT : T ∈ Φ.twoTrees 𝒟 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
      simp only [randMargEstCont, hT, ↓reduceIte]
  rw [pmfExp_congr_support _ hmatch, pmfExp_selectTreePMF_eq_sum_twoTrees Φ hc₀]
  by_cases hp_zero : p = 0
  · have hzero : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val = some T) = 0 := by
      intro T hT
      rw [selectTreePMF_prob_some Φ hT]
      have hpc0 : Φ.violProb c₀ = 0 :=
        le_antisymm ((hLLL.violProb_le c₀ hc₀).trans_eq hp_zero) (uniformProb_nonneg _)
      have hte0 : uniformProb (treeEvent Φ 𝒟 c₀ T) = 0 := by
        have hle := treeEvent_prob_le Φ hLLL hT
        rw [hpc0, zero_mul] at hle
        exact le_antisymm hle (uniformProb_nonneg _)
      rw [hte0, zero_mul]
    rw [Finset.sum_eq_zero fun T hT => by rw [hzero T hT, zero_mul]]
    have hpc0_nn : 0 ≤ Φ.violProb c₀ := uniformProb_nonneg _
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hLLL.p_nonneg (Ne.symm hp_zero)
    exact (Finset.sum_le_sum fun T hT =>
      tree_secondMoment_term_le Φ hLLL hD hT (hTree T hT)).trans
      (sum_twoTrees_secondMoment_le Φ hLLL hD hp_pos)

private lemma randMargEstCont_nonzeroProb_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒟) :
    pmfExp (selectTreePMF Φ 𝒟 c₀) (fun s => pmfNonzeroProb (randMargEstCont Φ 𝒟 c₀ s.val)) ≤
      Φ.violProb c₀ := by
  classical
  have hsupp_fin := selectTreePMF_support_finite Φ 𝒟 c₀
  have hle : pmfExp (selectTreePMF Φ 𝒟 c₀)
        (fun s => pmfNonzeroProb (randMargEstCont Φ 𝒟 c₀ s.val)) ≤
      pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.val ≠ none) := by
    rw [pmfProb_eq_pmfExp]
    refine pmfExp_mono _ (pmf_summable_of_finite_support hsupp_fin _)
      (pmf_summable_of_finite_support hsupp_fin _) fun s => ?_
    cases h1 : s.val with
    | none =>
      have hnz0 : pmfNonzeroProb (costPure (0 : ℝ)) = 0 := by
        rw [pmfNonzeroProb_def, pmfProb_costPure]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      simp only [randMargEstCont, hnz0, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    | some T =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      exact pmfProb_le_one _ _
  exact hle.trans (selectTreePMF_prob_ne_none_le Φ hc₀)

/-- **Lemma 5.6 (`lem:random-marginal-estimate-correctness`, Eq. 30)**:
under **Condition 1.1** (`cond:sym-counting-LLL`, `4 e p (D + 1)^2 ≤ 1`), for every subfamily
`𝒟 ⊆ 𝒞` and every `c₀ ∈ 𝒟`, `randMargEstPMF Φ 𝒟 c₀` (**Algorithm 2**, `RandMargEst`) satisfies
`RandMargEstSpec Φ 𝒟 c₀`: finite second moment and expected costs, unbiasedness
(`E[R̂] = r_{𝒟, c₀}`), second moment `E[R̂^2] ≤ 3 p_{c₀}`, and `Pr[R̂ ≠ 0] ≤ p_{c₀}`. -/
theorem randMargEstPMF_correctness (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟, RandMargEstSpec Φ 𝒟 c₀ := by
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟, RandMargEstSpec Φ 𝒟 c₀ by
    intro 𝒟 h𝒟 c₀ hc₀
    exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    have hTree : ∀ T ∈ Φ.twoTrees 𝒟 c₀, TreeContSpec Φ 𝒟 c₀ p T := fun T hT => by
      rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
      refine randMargEstTreePMF_spec Φ hLLL_D hD hT fun i => ?_
      have hsub_i : nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1) ⊆ 𝒟 :=
        (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
      have hlt_i : (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)).card < n := by
        rw [← hcard]
        exact nbrTwoPrefix_card_lt Φ hc₀T hT_sub (i.1 + 1)
      exact ih _ hlt_i _ (hsub_i.trans h𝒟) rfl _ (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i)
    have hK_all : ∀ s ∈ (selectTreePMF Φ 𝒟 c₀).support,
        HasFiniteMoments (randMargEstCont Φ 𝒟 c₀ s.val) := fun s hs => by
      cases h1 : s.val with
      | none => exact (costPure_moments 0).finite
      | some T =>
        have hT : T ∈ Φ.twoTrees 𝒟 c₀ := selectTreePMF_support_some_mem Φ hc₀ hs h1
        simp only [randMargEstCont, hT, ↓reduceIte]
        exact (hTree T hT).finite
    have hdef := randMargEstPMF_eq_costBind Φ hc₀
    have hbind := costBind_finite_moments (selectTreePMF Φ 𝒟 c₀)
      (selectTreePMF_support_finite Φ 𝒟 c₀) (randMargEstCont Φ 𝒟 c₀) hK_all
    refine ⟨hdef.symm ▸ hbind.finite, ?_, ?_, ?_⟩
    · rw [hdef, hbind.mean]
      exact randMargEstCont_unbiased Φ hLLL_D hD hc₀ hTree
    · rw [hdef, hbind.secondMoment]
      exact randMargEstCont_secondMoment_le Φ hLLL_D hD hc₀ hTree
    · rw [hdef, hbind.nonzeroProb]
      exact randMargEstCont_nonzeroProb_le Φ hc₀

end RandMargEstAlgo

end Papers.arxiv_2608_08616
