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
# Section 5.2: Randomized Marginal Estimator (Algorithm 2 & Lemma 13)

This module formalizes Algorithm 2 (`RandMargEst`) and **Lemma 13**
(`lem:random-marginal-estimate-correctness`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `singletonViolPMF`, `singletonRecipPMF`, and Eq. (27) `singletonRecipPMF_moments`.
- `costBind_finite_moments`: general finite-support monadic moment and cost decomposition.
- `randMargEstPMF` (Algorithm 2 `RandMargEst`) defined by strong recursion on `𝒞.card`.
- `randMargEstPMF_correctness` (Lemma 13, Eq. 30): finite moments, unbiasedness
  `E[R̂] = r_{𝒞, c₀}`, second moment `E[R̂^2] ≤ 3 p_{c₀}`, and `Pr[R̂ ≠ 0] ≤ p_{c₀}`.
-/

public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2608_08616

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma summable_of_finite_support' {α : Type*} {g : α → ℝ} {S : Set α}
    (hS : S.Finite) (hzero : ∀ x, x ∉ S → g x = 0) : Summable g :=
  summable_of_ne_finset_zero (s := hS.toFinset) fun x hx =>
    hzero x (by simpa [Set.Finite.mem_toFinset] using hx)

private lemma pmf_eq_zero_of_notMem_support {α : Type*} {μ : PMF α} {x : α}
    (hx : x ∉ μ.support) : μ x = 0 := by
  rw [PMF.mem_support_iff, not_not] at hx
  exact hx

/-! ### 4. Algorithm 2 (`RandMargEst`) and Lemma 13 -/

section SingletonEst

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Single independent violation test `1[¬b]` for constraint `b` (1 oracle query, 1 step). -/
@[expose] noncomputable def singletonViolPMF (Φ : CSPFormula V Q C) (b : C) : CostedPMF ℝ :=
  (uniformPMF (Assignment V Q)).map
    (fun σ => (if Φ.violates b σ then (1 : ℝ) else 0, 1, 1))

/-- Singleton reciprocal estimator `RecipEst({b}, b)` (Eq. 27): waiting count `N_b` of
independent product trials through the first satisfying assignment. -/
@[expose] noncomputable def singletonRecipPMF (Φ : CSPFormula V Q C) (b : C) : CostedPMF ℝ :=
  recipSeriesPMF (singletonViolPMF Φ b)

lemma singletonViolPMF_moments (Φ : CSPFormula V Q C) (b : C) :
    HasFiniteMoments (singletonViolPMF Φ b) ∧
    pmfMean (singletonViolPMF Φ b) = Φ.violProb b ∧
    pmfSecondMoment (singletonViolPMF Φ b) = Φ.violProb b ∧
    pmfNonzeroProb (singletonViolPMF Φ b) = Φ.violProb b ∧
    pmfExpQueries (singletonViolPMF Φ b) = 1 ∧
    pmfExpSteps (singletonViolPMF Φ b) = 1 := by
  let U : PMF (Assignment V Q) := uniformPMF (Assignment V Q)
  let g : Assignment V Q → ℝ × ℕ × ℕ := fun σ => (if Φ.violates b σ then (1 : ℝ) else 0, 1, 1)
  have hfin_nn : ∀ f : ℝ × ℕ × ℕ → ℝ, (∀ x, 0 ≤ f x) →
      Summable (fun x => (singletonViolPMF Φ b x).toReal * f x) ∧
      pmfExp (singletonViolPMF Φ b) f = pmfExp U (f ∘ g) := fun f hf =>
    pmfExp_map_nonneg U g hf (hasSum_fintype _).summable
  have hfin_abs : ∀ f : ℝ × ℕ × ℕ → ℝ,
      Summable (fun x => (singletonViolPMF Φ b x).toReal * |f x|) ∧
      pmfExp (singletonViolPMF Φ b) f = pmfExp U (f ∘ g) := fun f =>
    pmfExp_map_of_abs U g (hasSum_fintype _).summable
  have hprob : pmfExp U (fun σ => if Φ.violates b σ then (1 : ℝ) else 0) = Φ.violProb b := by
    have h := pmfProb_uniformOfFintype (α := Assignment V Q) (fun σ => Φ.violates b σ = true)
    have h1 : pmfExp U (fun σ => if Φ.violates b σ then (1 : ℝ) else 0) =
        pmfProb U (fun σ => Φ.violates b σ = true) := by
      unfold pmfProb pmfExp
      exact tsum_congr fun σ => by cases Φ.violates b σ <;> simp
    rw [h1]
    simpa [U, CSPFormula.violProb, uniformProb, CSPFormula.violSet] using h
  refine ⟨⟨(hfin_nn (fun z => z.1 ^ 2) (fun _ => sq_nonneg _)).1,
      (hfin_nn (fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)).1,
      (hfin_nn (fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)).1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pmfMean; rw [(hfin_abs (fun z => z.1)).2]; exact hprob
  · unfold pmfSecondMoment
    rw [(hfin_nn (fun z => z.1 ^ 2) (fun _ => sq_nonneg _)).2]
    have hsq : ((fun z : ℝ × ℕ × ℕ => z.1 ^ 2) ∘ g) =
        fun σ => if Φ.violates b σ then (1 : ℝ) else 0 := by
      ext σ; simp only [Function.comp_apply, g]; split_ifs <;> norm_num
    rw [hsq]; exact hprob
  · unfold pmfNonzeroProb pmfProb
    rw [(hfin_nn _ (fun _ => by split_ifs <;> norm_num)).2]
    refine (tsum_congr fun σ => ?_).trans hprob
    dsimp only [Function.comp_apply, g]
    cases Φ.violates b σ <;> simp
  · unfold pmfExpQueries
    rw [(hfin_nn (fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)).2]
    unfold pmfExp
    simp only [Function.comp_apply, g, Nat.cast_one, mul_one]
    exact pmf_toReal_tsum U
  · unfold pmfExpSteps
    rw [(hfin_nn (fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)).2]
    unfold pmfExp
    simp only [Function.comp_apply, g, Nat.cast_one, mul_one]
    exact pmf_toReal_tsum U

/-- **Eq. (27)**: exact moments and expected costs of the singleton reciprocal estimator
`RecipEst({b}, b)`. -/
theorem singletonRecipPMF_moments (Φ : CSPFormula V Q C) (b : C) (hp : Φ.violProb b < 1) :
    HasFiniteMoments (singletonRecipPMF Φ b) ∧
    pmfMean (singletonRecipPMF Φ b) = (1 - Φ.violProb b)⁻¹ ∧
    pmfSecondMoment (singletonRecipPMF Φ b) = (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2 ∧
    pmfExpQueries (singletonRecipPMF Φ b) = (1 - Φ.violProb b)⁻¹ ∧
    pmfExpSteps (singletonRecipPMF Φ b) = 2 / (1 - Φ.violProb b) := by
  have hm := singletonViolPMF_moments Φ b
  have hp0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
  have hrec := recipSeriesPMF_correctness (singletonViolPMF Φ b) hm.1
    (by rw [hm.2.1]; exact hp0) (by rw [hm.2.1]; exact hp)
    (by rw [hm.2.2.1]; exact hp) (by rw [hm.2.2.2.1]; exact hp)
  rw [hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2] at hrec
  rcases hrec with ⟨hfin, hmean, hsq, hq, ht⟩
  unfold singletonRecipPMF
  refine ⟨hfin, hmean, ?_, ?_, ?_⟩
  · rw [hsq]; ring
  · rw [hq]; ring
  · rw [ht]; ring

end SingletonEst

/-- Moment and cost decomposition for `costBind μ K` when `μ` has finite support
(specialized to `PMF.map` of a `Fintype`). -/
theorem costBind_finite_moments {α : Type*} (μ : CostedPMF α) (hsupp : μ.support.Finite)
    (K : α → CostedPMF ℝ) (hK : ∀ s ∈ μ.support, HasFiniteMoments (K s.1)) :
    HasFiniteMoments (costBind μ K) ∧
    pmfMean (costBind μ K) = ∑' s, (μ s).toReal * pmfMean (K s.1) ∧
    pmfSecondMoment (costBind μ K) = ∑' s, (μ s).toReal * pmfSecondMoment (K s.1) ∧
    pmfExpQueries (costBind μ K) =
      pmfExpQueries μ + ∑' s, (μ s).toReal * pmfExpQueries (K s.1) ∧
    pmfExpSteps (costBind μ K) =
      pmfExpSteps μ + ∑' s, (μ s).toReal * pmfExpSteps (K s.1) ∧
    pmfNonzeroProb (costBind μ K) = ∑' s, (μ s).toReal * pmfNonzeroProb (K s.1) := by
  classical
  let f : α × ℕ × ℕ → CostedPMF ℝ := fun s => addCost s.2.1 s.2.2 (K s.1)
  have hcb : costBind μ K = μ.bind f := rfl
  have hsum_fin : ∀ g : α × ℕ × ℕ → ℝ, Summable (fun s => (μ s).toReal * g s) := fun g =>
    summable_of_finite_support' hsupp fun s hs => by
      rw [pmf_eq_zero_of_notMem_support hs, ENNReal.toReal_zero, zero_mul]
  let pnz : ℝ × ℕ × ℕ → ℝ := fun z => @ite ℝ (z.1 ≠ 0) (Classical.propDecidable _) 1 0
  -- Inner expectation identities for `f s = addCost s.2.1 s.2.2 (K s.1)` on `s ∈ μ.support`.
  have hf_sq : ∀ s ∈ μ.support,
      Summable (fun z => (f s z).toReal * z.1 ^ 2) ∧
      pmfExp (f s) (fun z => z.1 ^ 2) = pmfSecondMoment (K s.1) := fun s hs => by
    exact pmfExp_map_nonneg (K s.1) _ (fun _ => sq_nonneg _) (hK s hs).summable_sq
  have hf_abs : ∀ s ∈ μ.support,
      Summable (fun z => (f s z).toReal * |z.1|) ∧
      pmfExp (f s) (fun z => z.1) = pmfMean (K s.1) := fun s hs =>
    pmfExp_map_of_abs (K s.1) _ (hK s hs).summable_abs
  have hf_nz : ∀ s ∈ μ.support,
      Summable (fun z => (f s z).toReal * pnz z) ∧
      pmfExp (f s) pnz = pmfNonzeroProb (K s.1) := fun s _ =>
    pmfExp_map_nonneg (K s.1) (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2)) (f := pnz)
      (fun _ => by dsimp only [pnz]; split_ifs <;> norm_num)
      (Summable.of_nonneg_of_le (fun _ => by dsimp only [pnz]; split_ifs <;> positivity)
        (fun x => by
          have := pmf_toReal_nonneg (K s.1) x
          dsimp only [Function.comp_apply, pnz]
          split_ifs <;> linarith)
        (pmf_toReal_summable (K s.1)))
  have hf_q : ∀ s ∈ μ.support,
      Summable (fun z => (f s z).toReal * (z.2.1 : ℝ)) ∧
      pmfExp (f s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries (K s.1) := fun s hs => by
    have hin : Summable (fun z : ℝ × ℕ × ℕ => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) := by
      have : (fun z : ℝ × ℕ × ℕ => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
          fun z => (K s.1 z).toReal * (z.2.1 : ℝ) + (s.2.1 : ℝ) * (K s.1 z).toReal := by
        ext z; push_cast; ring
      rw [this]; exact (hK s hs).summable_queries.add ((pmf_toReal_summable _).mul_left _)
    have hm := pmfExp_map_nonneg (K s.1) (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2))
      (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
    refine ⟨hm.1, ?_⟩
    dsimp only [f, addCost]
    rw [hm.2]; unfold pmfExpQueries pmfExp
    simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
        fun z => (K s.1 z).toReal * (z.2.1 : ℝ) + (s.2.1 : ℝ) * (K s.1 z).toReal := by
      ext z; push_cast; ring
    rw [this, (hK s hs).summable_queries.tsum_add ((pmf_toReal_summable _).mul_left _),
      tsum_mul_left, pmf_toReal_tsum, mul_one]; ring
  have hf_t : ∀ s ∈ μ.support,
      Summable (fun z => (f s z).toReal * (z.2.2 : ℝ)) ∧
      pmfExp (f s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + pmfExpSteps (K s.1) := fun s hs => by
    have hin : Summable (fun z : ℝ × ℕ × ℕ => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) := by
      have : (fun z : ℝ × ℕ × ℕ => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
          fun z => (K s.1 z).toReal * (z.2.2 : ℝ) + (s.2.2 : ℝ) * (K s.1 z).toReal := by
        ext z; push_cast; ring
      rw [this]; exact (hK s hs).summable_steps.add ((pmf_toReal_summable _).mul_left _)
    have hm := pmfExp_map_nonneg (K s.1) (fun z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2))
      (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
    refine ⟨hm.1, ?_⟩
    dsimp only [f, addCost]
    rw [hm.2]; unfold pmfExpSteps pmfExp
    simp only [Function.comp_apply]
    have : (fun z : ℝ × ℕ × ℕ => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
        fun z => (K s.1 z).toReal * (z.2.2 : ℝ) + (s.2.2 : ℝ) * (K s.1 z).toReal := by
      ext z; push_cast; ring
    rw [this, (hK s hs).summable_steps.tsum_add ((pmf_toReal_summable _).mul_left _),
      tsum_mul_left, pmf_toReal_tsum, mul_one]; ring
  -- Replace `f` by `f'` agreeing on `μ.support` and returning `costPure 0` outside `μ.support`.
  let f' : α × ℕ × ℕ → CostedPMF ℝ := fun s => if s ∈ μ.support then f s else costPure 0
  have hbind_eq : μ.bind f = μ.bind f' := by
    ext z
    simp only [PMF.bind_apply]
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ μ.support
    · simp only [f', hs, ↓reduceIte]
    · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs
      simp [h0]
  rw [hcb, hbind_eq]
  have hsq := pmfExp_bind_nonneg μ f' (h := fun z => z.1 ^ 2) (fun _ => sq_nonneg _)
    (fun s => by
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte]; exact (hf_sq s hs).1
      · simp only [f', hs, ↓reduceIte]; exact (costPure_moments 0).1.summable_sq)
    (hsum_fin _)
  have hval := pmfExp_bind_of_abs μ f' (h := fun z => z.1)
    (fun s => by
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte]; exact (hf_abs s hs).1
      · simp only [f', hs, ↓reduceIte]; exact (costPure_moments 0).1.summable_abs)
    (hsum_fin _)
  have hq := pmfExp_bind_nonneg μ f' (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => by
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte]; exact (hf_q s hs).1
      · simp only [f', hs, ↓reduceIte]; exact (costPure_moments 0).1.summable_queries)
    (hsum_fin _)
  have ht := pmfExp_bind_nonneg μ f' (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => by
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte]; exact (hf_t s hs).1
      · simp only [f', hs, ↓reduceIte]; exact (costPure_moments 0).1.summable_steps)
    (hsum_fin _)
  have hnz := pmfExp_bind_nonneg μ f' (h := pnz)
    (fun _ => by dsimp only [pnz]; split_ifs <;> norm_num)
    (fun s => by
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte]; exact (hf_nz s hs).1
      · simp only [f', hs, ↓reduceIte]
        exact Summable.of_nonneg_of_le (fun _ => by dsimp only [pnz]; split_ifs <;> positivity)
          (fun x => by
            have := pmf_toReal_nonneg (costPure (0 : ℝ)) x
            dsimp only [pnz]; split_ifs <;> linarith)
          (pmf_toReal_summable _))
    (hsum_fin _)
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change pmfExp (μ.bind f') (fun z => z.1) = _
    rw [hval.2]
    change (∑' s, (μ s).toReal * pmfExp (f' s) (fun z => z.1)) = _
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ μ.support
    · simp only [f', hs, ↓reduceIte, (hf_abs s hs).2]
    · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs; simp [h0]
  · change pmfExp (μ.bind f') (fun z => z.1 ^ 2) = _
    rw [hsq.2]
    change (∑' s, (μ s).toReal * pmfExp (f' s) (fun z => z.1 ^ 2)) = _
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ μ.support
    · simp only [f', hs, ↓reduceIte, (hf_sq s hs).2]
    · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs; simp [h0]
  · change pmfExp (μ.bind f') (fun z => (z.2.1 : ℝ)) = _
    rw [hq.2]
    change (∑' s, (μ s).toReal * pmfExp (f' s) (fun z => (z.2.1 : ℝ))) =
      (∑' s, (μ s).toReal * (s.2.1 : ℝ)) + _
    have heq : (fun s => (μ s).toReal * pmfExp (f' s) (fun z => (z.2.1 : ℝ))) =
        fun s => (μ s).toReal * (s.2.1 : ℝ) + (μ s).toReal * pmfExpQueries (K s.1) := by
      ext s
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte, (hf_q s hs).2]; ring
      · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs; simp [h0]
    rw [heq, (hsum_fin (fun s => (s.2.1 : ℝ))).tsum_add (hsum_fin _)]
  · change pmfExp (μ.bind f') (fun z => (z.2.2 : ℝ)) = _
    rw [ht.2]
    change (∑' s, (μ s).toReal * pmfExp (f' s) (fun z => (z.2.2 : ℝ))) =
      (∑' s, (μ s).toReal * (s.2.2 : ℝ)) + _
    have heq : (fun s => (μ s).toReal * pmfExp (f' s) (fun z => (z.2.2 : ℝ))) =
        fun s => (μ s).toReal * (s.2.2 : ℝ) + (μ s).toReal * pmfExpSteps (K s.1) := by
      ext s
      by_cases hs : s ∈ μ.support
      · simp only [f', hs, ↓reduceIte, (hf_t s hs).2]; ring
      · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs; simp [h0]
    rw [heq, (hsum_fin (fun s => (s.2.2 : ℝ))).tsum_add (hsum_fin _)]
  · change pmfExp (μ.bind f') pnz = _
    rw [hnz.2]
    change (∑' s, (μ s).toReal * pmfExp (f' s) pnz) = _
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ μ.support
    · simp only [f', hs, ↓reduceIte, (hf_nz s hs).2]
    · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs; simp [h0]

section RandMargEstAlgo

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- **Algorithm 2 (`RandMargEst`)**: recursive randomized estimator `R̂_{𝒞, c₀}` of the
marginal violation probability `r_{𝒞, c₀}`, defined by strong recursion on `𝒞.card`. -/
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
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp _hT
  exact nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 (i.1 + 1)

/-- Helper: collapsing a sum over `selectTreePMF Φ 𝒞 c₀` of a function vanishing at `none`
into a finite sum over `T ∈ Φ.twoTrees 𝒞 c₀`. -/
lemma tsum_selectTreePMF_eq_sum_twoTrees (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) (g : Finset C → ℝ) :
    ∑' s : Option (Finset C) × ℕ × ℕ,
      (selectTreePMF Φ 𝒞 c₀ s).toReal *
        (match s.1 with | none => 0 | some T => g T) =
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      pmfProb (selectTreePMF Φ 𝒞 c₀) (fun s => s.1 = some T) * g T := by
  classical
  set μ := selectTreePMF Φ 𝒞 c₀
  have hsupp_fin : μ.support.Finite := by
    have hsub : μ.support ⊆ Set.range (selectTreeOutcome Φ 𝒞 c₀) := by
      intro s hs
      rcases (PMF.mem_support_map_iff _ _ _).mp hs with ⟨ω, _, rfl⟩
      exact ⟨ω, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hsome_mem : ∀ s ∈ μ.support, ∀ T, s.1 = some T → T ∈ Φ.twoTrees 𝒞 c₀ := by
    intro s hs T hT
    obtain ⟨ω, _, hω⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    rw [← hω] at hT
    dsimp only [selectTreeOutcome] at hT
    by_cases h1 : c₀ ∈ violSetOfLocal Φ 𝒞 ω.1
    · simp only [h1, ↓reduceIte] at hT
      by_cases h2 : completeAssign Φ (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)) ω.1 ω.2 ∈
          Φ.solSet (freeOne Φ 𝒞 c₀ (canonicalTree Φ 𝒞 c₀ (violSetOfLocal Φ 𝒞 ω.1)))
      · simp only [h2, ↓reduceIte] at hT
        injection hT with hTeq; subst hTeq
        exact canonicalTree_mem_twoTrees Φ hc₀ h1
      · simp only [h2, ↓reduceIte] at hT
        cases hT
    · simp only [h1, ↓reduceIte] at hT
      cases hT
  have hpart : ∀ s : Option (Finset C) × ℕ × ℕ,
      (μ s).toReal * (match s.1 with | none => 0 | some T => g T) =
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ((μ s).toReal * (if s.1 = some T then (1 : ℝ) else 0)) * g T := by
    intro s
    by_cases hs : s ∈ μ.support
    · cases h1 : s.1 with
      | none => simp
      | some T₀ =>
        have hT₀ : T₀ ∈ Φ.twoTrees 𝒞 c₀ := hsome_mem s hs T₀ h1
        rw [Finset.sum_eq_single T₀]
        · simp
        · intro T _ hne; simp [hne.symm]
        · intro h; exact absurd hT₀ h
    · have h0 : μ s = 0 := pmf_eq_zero_of_notMem_support hs
      simp [h0]
  simp_rw [hpart]
  have hsumm : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      Summable (fun s => ((μ s).toReal * (if s.1 = some T then (1 : ℝ) else 0)) * g T) :=
    fun T _ => summable_of_finite_support' hsupp_fin fun s hs => by
      rw [pmf_eq_zero_of_notMem_support hs, ENNReal.toReal_zero, zero_mul, zero_mul]
  rw [Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [tsum_mul_right]
  congr 1
  unfold pmfProb pmfExp
  exact tsum_congr fun s => by by_cases h : s.1 = some T <;> simp [h]

/-- Numerical constant verification for Lemma 13 (`main.tex:1967-1973`). -/
lemma lemma13_constants {p : ℝ} {D : ℕ} (hp0 : 0 < p) (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let B : ℝ := (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))
    let H : ℝ := B ^ ((D + 1) ^ 2) * ((1 + p) / (1 - p)) ^ (D ^ 2)
    p * Γ < 1 / 10 ∧ p < 1 / 40 ∧ 3 * p * (D : ℝ) ^ 2 < 1 ∧
      H ≤ 3 * Real.exp (-3 * p * (D : ℝ) ^ 2) := by
  intro Γ B H
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by dsimp [Γ]; nlinarith
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpΓ_le : 4 * Real.exp 1 * (p * Γ) ≤ 1 := by
    dsimp [CountingLLLCondition] at hLLL
    dsimp [Γ]; linarith
  have hpΓ_lt1 : p * Γ < 1 / 10.87 := by nlinarith
  have hpΓ_lt : p * Γ < 1 / 10 := by linarith
  have hp_lt : p < 1 / 40 := by nlinarith
  have hD2_le : (D : ℝ) ^ 2 ≤ Γ := by dsimp [Γ]; nlinarith
  have h3pD2_lt : 3 * p * (D : ℝ) ^ 2 < 1 := by nlinarith
  refine ⟨hpΓ_lt, hp_lt, h3pD2_lt, ?_⟩
  have h1mp : 0 < 1 - p := by linarith
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have h1m3p : 0 < 1 - 3 * p := by linarith
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hHpos : 0 < H := by dsimp [H]; positivity
  -- Elementary log bounds: `log(1 + u) ≤ u` and `-log(1 - u) ≤ u / (1 - u)`.
  have hlog_neg : ∀ u : ℝ, 0 ≤ u → u < 1 → -Real.log (1 - u) ≤ u / (1 - u) := fun u _ hu1 => by
    have hpos : 0 < 1 - u := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [ne_of_gt hpos]; ring
    linarith
  have hlogB : Real.log B ≤ p * (2.48 + 3.25) := by
    have h1 : Real.log B =
        Real.log (1 + 1.2 * p) - Real.log (1 - 1.2 * p) - Real.log (1 - 3 * p) := by
      dsimp [B]
      rw [Real.log_div (by linarith) (by positivity),
        Real.log_mul (ne_of_gt h1m12p) (ne_of_gt h1m3p)]
      ring
    have ha : Real.log (1 + 1.2 * p) ≤ 1.2 * p := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1.2 * p); linarith
    have hb : -Real.log (1 - 1.2 * p) ≤ (1.2 * p) / (1 - 1.2 * p) :=
      hlog_neg (1.2 * p) (by linarith) (by linarith)
    have hc : -Real.log (1 - 3 * p) ≤ (3 * p) / (1 - 3 * p) :=
      hlog_neg (3 * p) (by linarith) (by linarith)
    have hb2 : 1.2 * p + (1.2 * p) / (1 - 1.2 * p) ≤ 2.48 * p := by
      have hdiv : (1.2 * p) / (1 - 1.2 * p) ≤ 1.28 * p := by
        rw [div_le_iff₀ h1m12p]; nlinarith
      linarith
    have hc2 : (3 * p) / (1 - 3 * p) ≤ 3.25 * p := by
      rw [div_le_iff₀ h1m3p]; nlinarith
    linarith
  have hlogR : Real.log ((1 + p) / (1 - p)) ≤ p * 2.06 := by
    rw [Real.log_div (by linarith) (ne_of_gt h1mp)]
    have ha : Real.log (1 + p) ≤ p := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + p); linarith
    have hb : -Real.log (1 - p) ≤ p / (1 - p) := hlog_neg p hp0.le (by linarith)
    have hb2 : p / (1 - p) ≤ 1.06 * p := by rw [div_le_iff₀ h1mp]; nlinarith
    linarith
  have hlogH : Real.log H + 3 * p * (D : ℝ) ^ 2 < 1 := by
    have hlogH_eq : Real.log H =
        Γ * Real.log B + (D : ℝ) ^ 2 * Real.log ((1 + p) / (1 - p)) := by
      dsimp [H, Γ]
      rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hBpos)) (pow_ne_zero _ (by positivity)),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlogH_eq]
    have h1 : Γ * Real.log B ≤ Γ * (p * (2.48 + 3.25)) :=
      mul_le_mul_of_nonneg_left hlogB (by linarith)
    have h2 : (D : ℝ) ^ 2 * Real.log ((1 + p) / (1 - p)) ≤ (D : ℝ) ^ 2 * (p * 2.06) :=
      mul_le_mul_of_nonneg_left hlogR (sq_nonneg _)
    have h3 : (D : ℝ) ^ 2 * (p * (2.06 + 3)) ≤ Γ * (p * (2.06 + 3)) :=
      mul_le_mul_of_nonneg_right hD2_le (by linarith)
    nlinarith
  have hexp : H * Real.exp (3 * p * (D : ℝ) ^ 2) < 3 := by
    have h1 : Real.exp (Real.log H + 3 * p * (D : ℝ) ^ 2) < Real.exp 1 :=
      Real.exp_lt_exp.mpr hlogH
    rw [Real.exp_add, Real.exp_log hHpos] at h1
    linarith
  have h2 := mul_le_mul_of_nonneg_right hexp.le (Real.exp_pos (-3 * p * (D : ℝ) ^ 2)).le
  have hcancel : Real.exp (3 * p * (D : ℝ) ^ 2) * Real.exp (-3 * p * (D : ℝ) ^ 2) = 1 := by
    rw [← Real.exp_add, show 3 * p * (D : ℝ) ^ 2 + -3 * p * (D : ℝ) ^ 2 = 0 by ring, Real.exp_zero]
  nlinarith [mul_assoc H (Real.exp (3 * p * (D : ℝ) ^ 2)) (Real.exp (-3 * p * (D : ℝ) ^ 2))]

/-- **Lemma 13 (`lem:random-marginal-estimate-correctness`, Eq. 30)**:
under the counting LLL condition `4 e p (D + 1)^2 ≤ 1`, for every subfamily `𝒟 ⊆ 𝒞` and
every `c₀ ∈ 𝒟`, `randMargEstPMF Φ 𝒟 c₀` has finite second moment and expected costs,
is unbiased (`E[R̂] = r_{𝒟, c₀}`), has second moment `E[R̂^2] ≤ 3 p_{c₀}`, and
satisfies `Pr[R̂ ≠ 0] ≤ p_{c₀}`. -/
theorem randMargEstPMF_correctness (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟,
      HasFiniteMoments (randMargEstPMF Φ 𝒟 c₀) ∧
      pmfMean (randMargEstPMF Φ 𝒟 c₀) = Φ.marginalViolProb 𝒟 c₀ ∧
      pmfSecondMoment (randMargEstPMF Φ 𝒟 c₀) ≤ 3 * Φ.violProb c₀ ∧
      pmfNonzeroProb (randMargEstPMF Φ 𝒟 c₀) ≤ Φ.violProb c₀ := by
  classical
  -- Strong induction on `n = 𝒟.card`.
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      HasFiniteMoments (randMargEstPMF Φ 𝒟 c₀) ∧
      pmfMean (randMargEstPMF Φ 𝒟 c₀) = Φ.marginalViolProb 𝒟 c₀ ∧
      pmfSecondMoment (randMargEstPMF Φ 𝒟 c₀) ≤ 3 * Φ.violProb c₀ ∧
      pmfNonzeroProb (randMargEstPMF Φ 𝒟 c₀) ≤ Φ.violProb c₀ by
    intro 𝒟 h𝒟 c₀ hc₀; exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hp0 : 0 ≤ p := hLLL.p_nonneg
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    have hpos_D : ∀ ℰ ⊆ 𝒟, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
      Φ.partitionFun_pos_of_countingLLL (hLLL_D.mono hℰ)
    have h2p_lt1 : 2 * p < 1 := two_mul_p_lt_one hp0 hD hLLL.lll
    have h3p_lt1 : 3 * p < 1 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hDsq : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
      have hcond := hLLL.lll
      dsimp [CountingLLLCondition] at hcond
      have hmul : 4 * Real.exp 1 * p * 4 ≤ 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hDsq (by positivity)
      nlinarith
    have hp_lt1 : p < 1 := by linarith
    -- Unfold `randMargEstPMF Φ 𝒟 c₀` as `costBind (selectTreePMF Φ 𝒟 c₀) K`.
    let K : Option (Finset C) → CostedPMF ℝ := fun opt =>
      match opt with
      | none => costPure 0
      | some T =>
        if _hT : T ∈ Φ.twoTrees 𝒟 c₀ then
          let sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
          let Rlist : List C := (canonicalRejected Φ 𝒟 c₀ T).sort (· ≤ ·)
          let Dlist : List C := nbrTwoList Φ 𝒟 c₀ T
          let recR : CostedPMF ℝ := costProdList 1 (Rlist.map (singletonRecipPMF Φ))
          let recD : CostedPMF ℝ :=
            costProdList 1 ((List.finRange Dlist.length).map fun i =>
              recipSeriesPMF (randMargEstPMF Φ
                (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2)))
          costMap 1 (fun x => sgn * x) (costMul 1 recR recD)
        else
          costPure 0
    have hdef : randMargEstPMF Φ 𝒟 c₀ = costBind (selectTreePMF Φ 𝒟 c₀) K := by
      rw [randMargEstPMF]
      simp only [hc₀, ↓reduceDIte]
      rfl
    -- Moments of `K (some T)` for every `T ∈ Φ.twoTrees 𝒟 c₀`.
    have hKT : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
        HasFiniteMoments (K (some T)) ∧
        pmfMean (K (some T)) =
          (-1 : ℝ) ^ (T.card - 1) *
            (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)⁻¹) *
            (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
              (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹) ∧
        pmfSecondMoment (K (some T)) ≤
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) *
            ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) ^ (nbrTwoList Φ 𝒟 c₀ T).length := by
      intro T hT
      have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
      set R := canonicalRejected Φ 𝒟 c₀ T
      set Rlist := R.sort (· ≤ ·)
      set Dlist := nbrTwoList Φ 𝒟 c₀ T
      have hR_sub : R ⊆ 𝒟 := (canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1).2.2.1
      -- Singleton reciprocal factors `recR`.
      have hR_each : ∀ μ ∈ Rlist.map (singletonRecipPMF Φ), HasFiniteMoments μ := by
        intro μ hμ
        rcases List.mem_map.mp hμ with ⟨b, hb, rfl⟩
        have hbD : b ∈ 𝒟 := hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb)
        exact (singletonRecipPMF_moments Φ b ((hLLL_D.violProb_le b hbD).trans_lt hp_lt1)).1
      have hrecR := costProdList_moments 1 (Rlist.map (singletonRecipPMF Φ)) hR_each
      -- Recursive reciprocal factors `recD`.
      let Drec : Fin Dlist.length → CostedPMF ℝ := fun i =>
        recipSeriesPMF (randMargEstPMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))
      have hD_each : ∀ i : Fin Dlist.length,
          HasFiniteMoments (Drec i) ∧
          pmfMean (Drec i) =
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))⁻¹ ∧
          pmfSecondMoment (Drec i) ≤ (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p)) := by
        intro i
        set 𝒟ᵢ := nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)
        set dᵢ := Dlist[i.1]'i.2
        have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒟 :=
          (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans (Finset.erase_subset _ _)
        have h𝒟ᵢ_lt : 𝒟ᵢ.card < n := by
          rw [← hcard]; exact nbrTwoPrefix_card_lt Φ hT'.2.1 hT'.1 (i.1 + 1)
        have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
        obtain ⟨hfin_i, hmean_i, hsq_i, hnz_i⟩ :=
          ih 𝒟ᵢ.card h𝒟ᵢ_lt 𝒟ᵢ (h𝒟ᵢ_sub.trans h𝒟) rfl dᵢ hdᵢ_mem
        have hmb := Φ.marginalViolProb_bounds (hLLL_D.mono h𝒟ᵢ_sub) hdᵢ_mem
        have hr0 : 0 ≤ Φ.marginalViolProb 𝒟ᵢ dᵢ := hmb.1
        have hp_di : Φ.violProb dᵢ ≤ p := hLLL_D.violProb_le dᵢ (h𝒟ᵢ_sub hdᵢ_mem)
        have hr_le : Φ.marginalViolProb 𝒟ᵢ dᵢ ≤ 1.2 * p := hmb.2
        have hr1 : Φ.marginalViolProb 𝒟ᵢ dᵢ < 1 := by linarith
        have hM_le : pmfSecondMoment (randMargEstPMF Φ 𝒟ᵢ dᵢ) ≤ 3 * p :=
          hsq_i.trans (by linarith)
        have hM1 : pmfSecondMoment (randMargEstPMF Φ 𝒟ᵢ dᵢ) < 1 := hM_le.trans_lt h3p_lt1
        have hτ1 : pmfNonzeroProb (randMargEstPMF Φ 𝒟ᵢ dᵢ) < 1 :=
          (hnz_i.trans hp_di).trans_lt hp_lt1
        have hrec := recipSeriesPMF_correctness (randMargEstPMF Φ 𝒟ᵢ dᵢ) hfin_i
          (by rw [hmean_i]; exact hr0) (by rw [hmean_i]; exact hr1) hM1 hτ1
        rw [hmean_i] at hrec
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        rw [hrec.2.2.1]
        have hden_pos : 0 < (1 - 1.2 * p) * (1 - 3 * p) :=
          mul_pos (by linarith) (by linarith)
        have hden_le : (1 - 1.2 * p) * (1 - 3 * p) ≤
            (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
              (1 - pmfSecondMoment (randMargEstPMF Φ 𝒟ᵢ dᵢ)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        calc (1 + Φ.marginalViolProb 𝒟ᵢ dᵢ) /
              ((1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
                (1 - pmfSecondMoment (randMargEstPMF Φ 𝒟ᵢ dᵢ)))
            ≤ (1 + 1.2 * p) /
              ((1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
                (1 - pmfSecondMoment (randMargEstPMF Φ 𝒟ᵢ dᵢ))) :=
              div_le_div_of_nonneg_right (by linarith) (hden_pos.le.trans hden_le)
          _ ≤ (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p)) :=
              div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
      have hrecD := costProdList_moments 1 ((List.finRange Dlist.length).map Drec) (by
        intro μ hμ; rcases List.mem_map.mp hμ with ⟨i, _, rfl⟩; exact (hD_each i).1)
      have hmul := costMul_moments 1 hrecR.1 hrecD.1
      -- Apply the deterministic sign `(-1)^{|T|-1}` via `costMap 1`.
      set sgn : ℝ := (-1 : ℝ) ^ (T.card - 1)
      have hsgn_sq : sgn ^ 2 = 1 := by
        dsimp [sgn]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      set base := costMul 1 (costProdList 1 (Rlist.map (singletonRecipPMF Φ)))
        (costProdList 1 ((List.finRange Dlist.length).map Drec))
      have hsq_map := pmfExp_map_nonneg base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _) (by
          have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * (sgn * z.1) ^ 2) =
              fun z => (base z).toReal * z.1 ^ 2 := by
            ext z; rw [mul_pow, hsgn_sq, one_mul]
          rw [this]; exact hmul.1.summable_sq)
      have hval_map := pmfExp_map_of_abs base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => z.1) (by
          have hsgn_abs : |sgn| = 1 := by simp [sgn]
          have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * |sgn * z.1|) =
              fun z => (base z).toReal * |z.1| := by
            ext z; rw [abs_mul, hsgn_abs, one_mul]
          rw [this]; exact hmul.1.summable_abs)
      have hq_map := pmfExp_map_nonneg base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hmul.1.summable_queries
      have ht_map := pmfExp_map_nonneg base (fun z => (sgn * z.1, z.2.1, z.2.2 + 1))
        (f := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) (by
          have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * ((z.2.2 + 1 : ℕ) : ℝ)) =
              fun z => (base z).toReal * (z.2.2 : ℝ) + (base z).toReal := by
            ext z; push_cast; ring
          rw [this]; exact hmul.1.summable_steps.add (pmf_toReal_summable _))
      have hK_eq : K (some T) = costMap 1 (fun x => sgn * x) base := by
        simp [K, hT, base, Drec, sgn, Rlist, Dlist, R]
      rw [hK_eq]
      refine ⟨⟨hsq_map.1, hq_map.1, ht_map.1⟩, ?_, ?_⟩
      · -- Mean of `K (some T)`
        unfold pmfMean costMap
        rw [hval_map.2]; unfold pmfExp
        simp only [Function.comp_apply]
        have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * (sgn * z.1)) =
            fun z => sgn * ((base z).toReal * z.1) := by ext z; ring
        rw [this, tsum_mul_left]
        change sgn * pmfMean base = _
        rw [hmul.2.1, hrecR.2.1, hrecD.2.1, List.map_map, List.map_map]
        have hprodR : (Rlist.map (pmfMean ∘ singletonRecipPMF Φ)).prod =
            ∏ b ∈ R, (1 - Φ.violProb b)⁻¹ := by
          have h1 : Rlist.map (pmfMean ∘ singletonRecipPMF Φ) =
              Rlist.map (fun b => (1 - Φ.violProb b)⁻¹) := by
            refine List.map_congr_left fun b hb => ?_
            have hbD : b ∈ 𝒟 := hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb)
            exact (singletonRecipPMF_moments Φ b ((hLLL_D.violProb_le b hbD).trans_lt hp_lt1)).2.1
          rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe]
          dsimp only [Rlist]; rw [Finset.sort_eq]; rfl
        have hprodD : ((List.finRange Dlist.length).map (pmfMean ∘ Drec)).prod =
            ∏ i : Fin Dlist.length,
              (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))⁻¹ := by
          have h1 : (List.finRange Dlist.length).map (pmfMean ∘ Drec) =
              (List.finRange Dlist.length).map (fun i =>
                ((1 : ℝ) -
                  Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) (Dlist[i.1]'i.2))⁻¹) :=
            List.map_congr_left fun i _ => (hD_each i).2.1
          rw [h1, ← Fin.prod_univ_def]
        rw [hprodR, hprodD, mul_assoc]
      · -- Second moment of `K (some T)`
        unfold pmfSecondMoment costMap
        rw [hsq_map.2]; unfold pmfExp
        simp only [Function.comp_apply]
        have : (fun z : ℝ × ℕ × ℕ => (base z).toReal * (sgn * z.1) ^ 2) =
            fun z => (base z).toReal * z.1 ^ 2 := by
          ext z; rw [mul_pow, hsgn_sq, one_mul]
        rw [this]
        change pmfSecondMoment base ≤ _
        rw [hmul.2.2.1, hrecR.2.2.1, hrecD.2.2.1, List.map_map, List.map_map]
        have hprodR : (Rlist.map (pmfSecondMoment ∘ singletonRecipPMF Φ)).prod =
            ∏ b ∈ R, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2 := by
          have h1 : Rlist.map (pmfSecondMoment ∘ singletonRecipPMF Φ) =
              Rlist.map (fun b => (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) := by
            refine List.map_congr_left fun b hb => ?_
            have hbD : b ∈ 𝒟 := hR_sub ((Finset.mem_sort (· ≤ ·)).mp hb)
            exact (singletonRecipPMF_moments Φ b
              ((hLLL_D.violProb_le b hbD).trans_lt hp_lt1)).2.2.1
          rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe]
          dsimp only [Rlist]; rw [Finset.sort_eq]; rfl
        have hprodD_le : ((List.finRange Dlist.length).map (pmfSecondMoment ∘ Drec)).prod ≤
            ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) ^ Dlist.length := by
          rw [← Fin.prod_univ_def]
          calc ∏ i : Fin Dlist.length, pmfSecondMoment (Drec i)
              ≤ ∏ _i : Fin Dlist.length, ((1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))) :=
                Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun z => by positivity)
                  (fun i _ => (hD_each i).2.2)
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprodR]
        refine mul_le_mul_of_nonneg_left hprodD_le (Finset.prod_nonneg fun b _ => ?_)
        have hp0b : 0 ≤ Φ.violProb b := uniformProb_nonneg _
        positivity
    -- Apply `costBind_finite_moments`.
    have hsupp_fin : (selectTreePMF Φ 𝒟 c₀).support.Finite := by
      have hsub : (selectTreePMF Φ 𝒟 c₀).support ⊆ Set.range (selectTreeOutcome Φ 𝒟 c₀) := by
        intro s hs
        rcases (PMF.mem_support_map_iff _ _ _).mp hs with ⟨ω, _, rfl⟩
        exact ⟨ω, rfl⟩
      exact (Set.finite_range _).subset hsub
    have hK_all : ∀ s ∈ (selectTreePMF Φ 𝒟 c₀).support, HasFiniteMoments (K s.1) := by
      intro s _
      cases s.1 with
      | none => exact (costPure_moments 0).1
      | some T =>
        by_cases hT : T ∈ Φ.twoTrees 𝒟 c₀
        · exact (hKT T hT).1
        · simp only [K, hT, ↓reduceDIte]; exact (costPure_moments 0).1
    have hbind := costBind_finite_moments (selectTreePMF Φ 𝒟 c₀) hsupp_fin K hK_all
    rw [hdef]
    refine ⟨hbind.1, ?_, ?_, ?_⟩
    · -- 1. Unbiasedness: `pmfMean (randMargEstPMF Φ 𝒟 c₀) = r_{𝒟, c₀}`.
      rw [hbind.2.1]
      have hmatch : ∀ s : Option (Finset C) × ℕ × ℕ,
          (selectTreePMF Φ 𝒟 c₀ s).toReal * pmfMean (K s.1) =
          (selectTreePMF Φ 𝒟 c₀ s).toReal *
            (match s.1 with | none => 0 | some T => pmfMean (K (some T))) := fun s => by
        cases s.1
        · simp [K, (costPure_moments 0).2.1]
        · rfl
      simp_rw [hmatch]
      rw [tsum_selectTreePMF_eq_sum_twoTrees Φ hc₀, twoTree_expansion_alternate Φ hc₀ hpos_D]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [selectTreePMF_prob_some Φ hT, (hKT T hT).2.1]
      have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
      have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
        (canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1).2.2.1
      have hcancel :
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
            (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun b hb => ?_
        have hne : 1 - Φ.violProb b ≠ 0 := by
          have := (hLLL_D.violProb_le b (hR_sub hb)).trans_lt hp_lt1; linarith
        exact mul_inv_cancel₀ hne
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
    · -- 2. Second moment bound: `pmfSecondMoment ≤ 3 p_{c₀}` (Eq. 31–32 + Lagrange inversion).
      rw [hbind.2.2.1]
      have hmatch : ∀ s : Option (Finset C) × ℕ × ℕ,
          (selectTreePMF Φ 𝒟 c₀ s).toReal * pmfSecondMoment (K s.1) =
          (selectTreePMF Φ 𝒟 c₀ s).toReal *
            (match s.1 with | none => 0 | some T => pmfSecondMoment (K (some T))) := fun s => by
        cases s.1
        · simp [K, (costPure_moments 0).2.2.1]
        · rfl
      simp_rw [hmatch]
      rw [tsum_selectTreePMF_eq_sum_twoTrees Φ hc₀]
      by_cases hp_zero : p = 0
      · -- Degenerate case `p = 0`: every `treeEvent` has probability 0.
        have hzero : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) = 0 := by
          intro T hT
          rw [selectTreePMF_prob_some Φ hT]
          have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
          have hle : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ Φ.violProb c₀ := by
            have hsub : treeEvent Φ 𝒟 c₀ T ⊆ Φ.violSet c₀ := fun σ hσ => by
              have hv := (CSPFormula.mem_allViolSet_iff Φ T σ).mp (Finset.mem_inter.mp hσ).1
              exact (CSPFormula.mem_violSet_iff Φ c₀ σ).mpr (hv c₀ hT'.2.1)
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
              (by positivity)
          have hpc0 : Φ.violProb c₀ = 0 :=
            le_antisymm ((hLLL_D.violProb_le c₀ hc₀).trans_eq hp_zero) (uniformProb_nonneg _)
          have hte0 : uniformProb (treeEvent Φ 𝒟 c₀ T) = 0 :=
            le_antisymm (hle.trans_eq hpc0) (uniformProb_nonneg _)
          simp [hte0]
        rw [Finset.sum_eq_zero fun T hT => by rw [hzero T hT, zero_mul]]
        have : 0 ≤ Φ.violProb c₀ := uniformProb_nonneg _
        linarith
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
        set B : ℝ := (1 + 1.2 * p) / ((1 - 1.2 * p) * (1 - 3 * p))
        set H : ℝ := B ^ ((D + 1) ^ 2) * ((1 + p) / (1 - p)) ^ (D ^ 2)
        have hconst := lemma13_constants hp_pos hD hLLL.lll
        have hB_ge1 : 1 ≤ B := by
          dsimp [B]
          rw [one_le_div (mul_pos (by linarith) (by linarith))]
          nlinarith
        have hRfac_ge1 : 1 ≤ (1 + p) / (1 - p) := by
          rw [one_le_div (by linarith)]; linarith
        have hH_pos : 0 < H := by dsimp [H]; positivity
        -- Bound each `T`-term by `p_{c₀} * p^{|T|-1} * H^{|T|}` (Eq. 31).
        have hterm_le : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
            pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
              pmfSecondMoment (K (some T)) ≤
            Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card := by
          intro T hT
          have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
          have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
            (canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1).2.2.1
          rw [selectTreePMF_prob_some Φ hT]
          have hprob_nn : 0 ≤ uniformProb (treeEvent Φ 𝒟 c₀ T) *
              ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) :=
            mul_nonneg (uniformProb_nonneg _) (Finset.prod_nonneg fun b hb => by
              have := (hLLL_D.violProb_le b (hR_sub hb)).trans_lt hp_lt1; linarith)
          have h1 := mul_le_mul_of_nonneg_left (hKT T hT).2.2 hprob_nn
          -- Simplify `(1 - p_b) * (1 + p_b) / (1 - p_b)^2 = (1 + p_b) / (1 - p_b)`.
          have hRprod :
              (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
                (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) ≤
              ((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) := by
            rw [← Finset.prod_mul_distrib]
            have heach : ∀ b ∈ canonicalRejected Φ 𝒟 c₀ T,
                (1 - Φ.violProb b) * ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) ≤
                  (1 + p) / (1 - p) := by
              intro b hb
              have hpb : Φ.violProb b ≤ p := hLLL_D.violProb_le b (hR_sub hb)
              have hpb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
              have hne : 1 - Φ.violProb b ≠ 0 := by linarith
              have heq : (1 - Φ.violProb b) * ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) =
                  (1 + Φ.violProb b) / (1 - Φ.violProb b) := by field_simp [hne]
              rw [heq, div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
            calc ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T,
                  (1 - Φ.violProb b) * ((1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2)
                ≤ ∏ _b ∈ canonicalRejected Φ 𝒟 c₀ T, ((1 + p) / (1 - p)) :=
                  Finset.prod_le_prod₀ (fun b hb => by
                    have hlt : Φ.violProb b < 1 :=
                      (hLLL_D.violProb_le b (hR_sub hb)).trans_lt hp_lt1
                    have hnn : 0 ≤ Φ.violProb b := uniformProb_nonneg _
                    have h1mb : 0 ≤ 1 - Φ.violProb b := by linarith
                    positivity) heach
              _ = ((1 + p) / (1 - p)) ^ (canonicalRejected Φ 𝒟 c₀ T).card := Finset.prod_const _
              _ ≤ ((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) :=
                  pow_le_pow_right₀ hRfac_ge1 (card_canonicalRejected_le Φ hLLL_D.depDeg_le hT)
          have hBpow : B ^ (nbrTwoList Φ 𝒟 c₀ T).length ≤ B ^ ((D + 1) ^ 2 * T.card) :=
            pow_le_pow_right₀ hB_ge1 (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)
          have hHpow : B ^ ((D + 1) ^ 2 * T.card) * ((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) =
              H ^ T.card := by
            dsimp [H]; rw [mul_pow, ← pow_mul, ← pow_mul]
          -- Bound `uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ p_{c₀} * p^{|T| - 1}`.
          have hE_le : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ Φ.violProb c₀ * p ^ (T.card - 1) := by
            have hsub : treeEvent Φ 𝒟 c₀ T ⊆ Φ.allViolSet T := Finset.inter_subset_left
            have hle1 : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ uniformProb (Φ.allViolSet T) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
                (by positivity)
            rw [uniformProb_allViolSet_of_indep Φ hT'.1 hT'.2.2.2.1] at hle1
            rw [← Finset.mul_prod_erase T _ hT'.2.1] at hle1
            have hrest : ∏ c ∈ T.erase c₀, Φ.violProb c ≤ p ^ (T.card - 1) := by
              calc ∏ c ∈ T.erase c₀, Φ.violProb c
                  ≤ ∏ _c ∈ T.erase c₀, p :=
                    Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
                      (fun c hc => hLLL_D.violProb_le c (hT'.1 (Finset.mem_of_mem_erase hc)))
                _ = p ^ (T.erase c₀).card := Finset.prod_const _
                _ = p ^ (T.card - 1) := by rw [Finset.card_erase_of_mem hT'.2.1]
            exact hle1.trans (mul_le_mul_of_nonneg_left hrest (uniformProb_nonneg _))
          calc (uniformProb (treeEvent Φ 𝒟 c₀ T) *
                  ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
                pmfSecondMoment (K (some T))
              ≤ (uniformProb (treeEvent Φ 𝒟 c₀ T) *
                  ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
                ((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) *
                  B ^ (nbrTwoList Φ 𝒟 c₀ T).length) := h1
            _ = uniformProb (treeEvent Φ 𝒟 c₀ T) *
                (((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b)) *
                  ∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b) ^ 2) *
                  B ^ (nbrTwoList Φ 𝒟 c₀ T).length) := by ring
            _ ≤ (Φ.violProb c₀ * p ^ (T.card - 1)) *
                (((1 + p) / (1 - p)) ^ (D ^ 2 * T.card) * B ^ ((D + 1) ^ 2 * T.card)) := by
                refine mul_le_mul hE_le (mul_le_mul hRprod hBpow (by positivity) (by positivity))
                  (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun b hb => by
                    have := (hLLL_D.violProb_le b (hR_sub hb)).trans_lt hp_lt1; linarith)
                    (Finset.prod_nonneg fun b _ => by
                      have : 0 ≤ Φ.violProb b := uniformProb_nonneg _; positivity)) (by positivity))
                  (mul_nonneg (uniformProb_nonneg _) (pow_nonneg hp0 _))
            _ = Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card := by
                rw [mul_comm (((1 + p) / (1 - p)) ^ _), hHpow, mul_assoc]
        -- Group by tree size `t ∈ Icc 1 𝒟.card` and apply `card_twoTrees_size_le_upsilon`.
        have hgroup : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
              pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
                pmfSecondMoment (K (some T)) ≤
            ∑ t ∈ Finset.Icc 1 𝒟.card,
              (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
                (Φ.violProb c₀ * p ^ (t - 1) * H ^ t) := by
          have hfiber : ∑ T ∈ Φ.twoTrees 𝒟 c₀,
                Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card =
              ∑ t ∈ Finset.Icc 1 𝒟.card,
                (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
                  (Φ.violProb c₀ * p ^ (t - 1) * H ^ t) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒟.card)]
            · refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
                Finset.sum_const, nsmul_eq_mul]
            · intro T hT
              have hT' := (mem_twoTrees_iff Φ 𝒟 c₀ T).mp hT
              exact Finset.mem_Icc.mpr
                ⟨Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩, Finset.card_le_card hT'.1⟩
          exact (Finset.sum_le_sum hterm_le).trans_eq hfiber
        have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
          positivity
        have hpD2_pos : 0 < p * (D : ℝ) ^ 2 := mul_pos hp_pos hD2_pos
        have hseries : ∑ t ∈ Finset.Icc 1 𝒟.card,
              (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
                (Φ.violProb c₀ * p ^ (t - 1) * H ^ t) ≤
            (Φ.violProb c₀ / (p * (D : ℝ) ^ 2)) *
              ∑ t ∈ Finset.Icc 1 𝒟.card, upsilon t * (p * (D : ℝ) ^ 2 * H) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hcnt := card_twoTrees_size_le_upsilon Φ hLLL_D.depDeg_le c₀ ht1
          have hpc0 : 0 ≤ Φ.violProb c₀ := uniformProb_nonneg _
          have h1 := mul_le_mul_of_nonneg_right hcnt
            (mul_nonneg (mul_nonneg hpc0 (pow_nonneg hp0 (t - 1))) (pow_nonneg hH_pos.le t))
          refine h1.trans_eq ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
          simp only [Nat.add_sub_cancel, pow_succ, mul_pow]
          field_simp [ne_of_gt hpD2_pos]
        have hlag : ∑ t ∈ Finset.Icc 1 𝒟.card, upsilon t * (p * (D : ℝ) ^ 2 * H) ^ t ≤
            3 * p * (D : ℝ) ^ 2 := by
          have hz_le : p * (D : ℝ) ^ 2 * H ≤
              (3 * p * (D : ℝ) ^ 2) * Real.exp (-(3 * p * (D : ℝ) ^ 2)) := by
            have h4 : p * (D : ℝ) ^ 2 * H ≤
                p * (D : ℝ) ^ 2 * (3 * Real.exp (-3 * p * (D : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hconst.2.2.2 hpD2_pos.le
            have hneg : -(3 * p * (D : ℝ) ^ 2) = -3 * p * (D : ℝ) ^ 2 := by ring
            rw [hneg]; linarith
          exact sum_upsilon_pow_le_of_le_mul_exp_neg (by positivity) hconst.2.2.1
            (by positivity) hz_le 𝒟.card
        calc ∑ T ∈ Φ.twoTrees 𝒟 c₀,
              pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 = some T) *
                pmfSecondMoment (K (some T))
            ≤ (Φ.violProb c₀ / (p * (D : ℝ) ^ 2)) *
                ∑ t ∈ Finset.Icc 1 𝒟.card, upsilon t * (p * (D : ℝ) ^ 2 * H) ^ t :=
              hgroup.trans hseries
          _ ≤ (Φ.violProb c₀ / (p * (D : ℝ) ^ 2)) * (3 * p * (D : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hlag (div_nonneg (uniformProb_nonneg _) hpD2_pos.le)
          _ = 3 * Φ.violProb c₀ := by field_simp [ne_of_gt hpD2_pos]
    · -- 3. Nonzero probability bound: `Pr[R̂ ≠ 0] ≤ p_{c₀}`.
      rw [hbind.2.2.2.2.2]
      have hle : ∑' s : Option (Finset C) × ℕ × ℕ,
            (selectTreePMF Φ 𝒟 c₀ s).toReal * pmfNonzeroProb (K s.1) ≤
          pmfProb (selectTreePMF Φ 𝒟 c₀) (fun s => s.1 ≠ none) := by
        unfold pmfProb pmfExp
        refine (summable_of_finite_support' hsupp_fin fun s hs => by
            rw [pmf_eq_zero_of_notMem_support hs, ENNReal.toReal_zero, zero_mul]).tsum_le_tsum
          (fun s => ?_)
          (summable_of_finite_support' hsupp_fin fun s hs => by
            rw [pmf_eq_zero_of_notMem_support hs, ENNReal.toReal_zero, zero_mul])
        rcases s with ⟨opt, q, t⟩
        cases opt with
        | none =>
          have hnz0 : pmfNonzeroProb (costPure (0 : ℝ)) = 0 := by
            unfold pmfNonzeroProb pmfProb pmfExp costPure
            refine (tsum_congr fun x => ?_).trans tsum_zero
            by_cases hx : x = ((0 : ℝ), 0, 0)
            · subst hx; simp
            · simp [PMF.pure_apply, hx]
          simp [K, hnz0]
        | some T =>
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, mul_one]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pmfProb_le_one _ _)
      exact hle.trans (selectTreePMF_prob_ne_none_le Φ hc₀)

end RandMargEstAlgo

end Papers.arxiv_2608_08616
