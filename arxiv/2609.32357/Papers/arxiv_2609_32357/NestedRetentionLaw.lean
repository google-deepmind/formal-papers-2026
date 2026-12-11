/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PPTransferSampling
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Ring

/-! # Coupling nested retention under a deletion

The first stage is coupled by identical coins on the surviving occurrences.
Given the first stage, the second uses a common uniformly sampled retention
probability and identical coins on the surviving occurrences.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

variable {C V : Type} [Fintype V]

/-- Expected value after retaining occurrences independently at a uniform probability. -/
@[expose] def uniformRetentionExpectation (K : Multiset C) (f : Multiset C → ℝ) : ℝ :=
  (K.powerset.map fun T => averagedRetentionWeight 1 K T * f T).sum

private theorem averagedRetentionWeight_one_nonneg (K T : Multiset C) :
    0 ≤ averagedRetentionWeight 1 K T :=
  averagedRetentionWeight_nonneg K T zero_le_one le_rfl

private theorem averagedRetentionWeight_one_normalized (K : Multiset C) :
    (K.powerset.map fun T => ENNReal.ofReal (averagedRetentionWeight 1 K T)).sum = 1 := by
  rw [← ofReal_sum_map _ _ (fun T _ => averagedRetentionWeight_one_nonneg _ T),
    averagedRetentionWeight_sum K one_pos, ENNReal.ofReal_one]

/-- Output law from independently retaining occurrences at a common uniform probability. -/
def averagedRetentionLaw (K : Multiset C) (μ : Multiset C → OutputLaw V) : OutputLaw V :=
  OutputLaw.multisetMixture K.powerset (fun T => ENNReal.ofReal (averagedRetentionWeight 1 K T))
    (averagedRetentionWeight_one_normalized K) μ

/-- Integration against the law averages the conditional expectations over retained sets. -/
theorem integral_averagedRetentionLaw (K : Multiset C) (μ : Multiset C → OutputLaw V)
    (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(averagedRetentionLaw K μ).measure) =
      uniformRetentionExpectation K (fun T => ∫ x, f x ∂(μ T).measure) := by
  simp only [averagedRetentionLaw, OutputLaw.integral_multisetMixture, uniformRetentionExpectation,
    ENNReal.toReal_ofReal (averagedRetentionWeight_one_nonneg _ _)]

/-- Coupling two outputs with the same uniformly retained multiset. -/
theorem wasserstein_averagedRetentionLaws_le (K : Multiset C) (μ ν : Multiset C → OutputLaw V) :
    wasserstein (averagedRetentionLaw K μ) (averagedRetentionLaw K ν) ≤
      uniformRetentionExpectation K (fun T => wasserstein (μ T) (ν T)) := by
  simpa only [averagedRetentionLaw, uniformRetentionExpectation,
    ENNReal.toReal_ofReal (averagedRetentionWeight_one_nonneg _ _)] using
      wasserstein_multisetMixture_le K.powerset
        (fun T => ENNReal.ofReal (averagedRetentionWeight 1 K T))
        (averagedRetentionWeight_one_normalized K) μ ν

private theorem law_eq_of_measure_eq {μ ν : OutputLaw V} (h : μ.measure = ν.measure) :
    μ = ν :=
  WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

/-- Couple the uniformly retained set before and after one deletion by sharing the
threshold and all surviving coins. The only charged branch retains the deleted occurrence. -/
theorem wasserstein_averagedRetentionLaw_cons_weighted_le (c : C) (K : Multiset C)
    (μ : Multiset C → OutputLaw V) :
    wasserstein (averagedRetentionLaw (c ::ₘ K) μ) (averagedRetentionLaw K μ) ≤
      (K.powerset.map fun T => averagedRetentionWeight 1 (c ::ₘ K) (c ::ₘ T) *
        wasserstein (μ (c ::ₘ T)) (μ T)).sum := by
  let cases : Multiset (Multiset C ⊕ Multiset C) := K.powerset.map Sum.inl + K.powerset.map Sum.inr
  let before : Multiset C ⊕ Multiset C → Multiset C := Sum.elim id (Multiset.cons c)
  let after : Multiset C ⊕ Multiset C → Multiset C := Sum.elim id id
  let w : Multiset C ⊕ Multiset C → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (averagedRetentionWeight 1 (c ::ₘ K) (before s))
  have hbefore : cases.map before = (c ::ₘ K).powerset := by
    simp [cases, before, Multiset.powerset_cons, Multiset.map_map, Function.comp_def]
  have hw : (cases.map w).sum = 1 := by
    have heq : cases.map w = ((c ::ₘ K).powerset.map
        fun T => ENNReal.ofReal (averagedRetentionWeight 1 (c ::ₘ K) T)) := by
      rw [← hbefore, Multiset.map_map]
      rfl
    exact heq ▸ averagedRetentionWeight_one_normalized (c ::ₘ K)
  have hfst : averagedRetentionLaw (c ::ₘ K) μ =
      OutputLaw.multisetMixture cases w hw (μ ∘ before) := by
    apply law_eq_of_measure_eq
    simp only [averagedRetentionLaw, OutputLaw.measure_multisetMixture, w, Function.comp_def]
    rw [← hbefore, Multiset.map_map]
    rfl
  have hsnd : averagedRetentionLaw K μ = OutputLaw.multisetMixture cases w hw (μ ∘ after) := by
    apply law_eq_of_measure_eq
    simp only [averagedRetentionLaw, OutputLaw.measure_multisetMixture, cases, w, before, after,
      Function.comp_def, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Sum.elim_inl,
      Sum.elim_inr, id_eq]
    rw [← Multiset.sum_map_add]
    apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro T hT
    rw [← add_smul, ← ENNReal.ofReal_add (averagedRetentionWeight_one_nonneg _ _)
      (averagedRetentionWeight_one_nonneg _ _),
      averagedRetentionWeight_cons_add c (Multiset.mem_powerset.mp hT) 1]
  rw [hfst, hsnd]
  simpa only [cases, w, before, after, Function.comp_def, Multiset.map_add, Multiset.map_map,
    Multiset.sum_add, Sum.elim_inl, Sum.elim_inr, id_eq, wasserstein_self, mul_zero,
    Multiset.map_const', Multiset.sum_replicate, nsmul_zero, zero_add,
    ENNReal.toReal_ofReal (averagedRetentionWeight_one_nonneg _ _)] using
      wasserstein_multisetMixture_le cases w hw (μ ∘ before) (μ ∘ after)

/-- A deletion's cost is bounded by averaging the two possible outputs over surviving
retained sets. This includes the cases where the deleted occurrence is omitted for free. -/
theorem wasserstein_averagedRetentionLaw_cons_le (c : C) (K : Multiset C)
    (μ : Multiset C → OutputLaw V) :
    wasserstein (averagedRetentionLaw (c ::ₘ K) μ) (averagedRetentionLaw K μ) ≤
      uniformRetentionExpectation K (fun T => wasserstein (μ (c ::ₘ T)) (μ T)) := by
  apply (wasserstein_averagedRetentionLaw_cons_weighted_le c K μ).trans
  apply Multiset.sum_map_le_sum_map
  intro T hT
  apply mul_le_mul_of_nonneg_right _ (wasserstein_nonneg _ _)
  rw [← averagedRetentionWeight_cons_add c (Multiset.mem_powerset.mp hT) 1]
  exact le_add_of_nonneg_left (averagedRetentionWeight_one_nonneg _ _)

variable [DecidableEq C]

/-- First retain with probability `a`, then uniformly retain from the remaining occurrences. -/
def nestedRetentionLaw (I : Multiset C) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (μ : Multiset C → Multiset C → OutputLaw V) : OutputLaw V :=
  retainedLaw I a ha ha' (fun E => averagedRetentionLaw (I - E) (μ E))

/-- Integration against nested retention is iterated expectation for the two stages. -/
theorem integral_nestedRetentionLaw (I : Multiset C) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (μ : Multiset C → Multiset C → OutputLaw V) (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(nestedRetentionLaw I a ha ha' μ).measure) =
      retentionExpectation I (fun E => uniformRetentionExpectation (I - E)
        (fun T => ∫ x, f x ∂(μ E T).measure)) a := by
  simp only [nestedRetentionLaw, integral_retainedLaw, integral_averagedRetentionLaw]

/-- Deleting one marked occurrence charges the cost of removing it from the first
stage with probability `a`, and the cost of removing it from additional retention. -/
theorem wasserstein_nestedRetentionLaw_cons_le (c : C) (J : Multiset C) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (μ : Multiset C → Multiset C → OutputLaw V) :
    wasserstein (nestedRetentionLaw (c ::ₘ J) a ha ha' μ) (nestedRetentionLaw J a ha ha' μ) ≤
      a * retentionExpectation J (fun E => uniformRetentionExpectation (J - E)
        (fun T => wasserstein (μ (c ::ₘ E) T) (μ E (c ::ₘ T)))) a +
      retentionExpectation J (fun E => uniformRetentionExpectation (J - E)
        (fun T => wasserstein (μ E (c ::ₘ T)) (μ E T))) a := by
  let f (E : Multiset C) := uniformRetentionExpectation (J - E)
    (fun T => wasserstein (μ (c ::ₘ E) T) (μ E (c ::ₘ T)))
  let g (E : Multiset C) := uniformRetentionExpectation (J - E)
    (fun T => wasserstein (μ E (c ::ₘ T)) (μ E T))
  have hcoin (ν : OutputLaw V) : coinMixture a ha ha' ν ν = ν := by
    apply law_eq_of_measure_eq
    rw [measure_coinMixture, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ha') ha]
    simp
  change _ ≤ a * retentionExpectation J f a + retentionExpectation J g a
  rw [← retentionExpectation_mul_const, ← retentionExpectation_add_fun]
  simp only [nestedRetentionLaw, retainedLaw_cons]
  apply (wasserstein_retainedLaw_le J a ha ha' _ _).trans
  apply retentionExpectation_mono ha ha'
  intro E hE
  rw [Multiset.cons_sub_of_le c hE, Multiset.sub_cons, Multiset.erase_cons_head]
  let ν := averagedRetentionLaw (J - E) (μ E)
  let ν₀ := averagedRetentionLaw (c ::ₘ (J - E)) (μ E)
  let ν₁ := averagedRetentionLaw (J - E) (μ (c ::ₘ E))
  let ρ := averagedRetentionLaw (J - E) (fun T => μ E (c ::ₘ T))
  have h₀ : wasserstein ν₀ ν ≤ g E := wasserstein_averagedRetentionLaw_cons_le c (J - E) (μ E)
  have h₁ : wasserstein ν₁ ρ ≤ f E := wasserstein_averagedRetentionLaws_le (J - E) _ _
  have h₂ : wasserstein ρ ν ≤ g E := wasserstein_averagedRetentionLaws_le (J - E) _ _
  change wasserstein (coinMixture a ha ha' ν₀ ν₁) ν ≤ a * f E + g E
  calc
    _ = wasserstein (coinMixture a ha ha' ν₀ ν₁) (coinMixture a ha ha' ν ν) :=
      congrArg (wasserstein _) (hcoin ν).symm
    _ ≤ (1 - a) * wasserstein ν₀ ν + a * wasserstein ν₁ ν :=
      wasserstein_coinMixtures_le a ha ha' ν₀ ν₁ ν ν
    _ ≤ (1 - a) * g E + a * (f E + g E) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha'))
        (mul_le_mul_of_nonneg_left ((wasserstein_triangle ν₁ ρ ν).trans (add_le_add h₁ h₂)) ha)
    _ = a * f E + g E := by ring

end

end

end Papers.arxiv_2609_32357
