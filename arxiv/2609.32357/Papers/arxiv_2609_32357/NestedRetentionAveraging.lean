/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.NestedRetention
public import Papers.arxiv_2609_32357.NestedRetentionLaw
import Mathlib.Tactic

/-!
# Averaging deletion costs for nested retention

Regroup the first-stage deletion comparisons by the original first retained
set. Regroup the second-stage comparisons by the first retained set with
the marked occurrence absent. The latter changes the sampling weight by
the reciprocal of the first-stage omission probability.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory

variable {C : Type}

/-- A finite sum of statistics commutes with the uniform-threshold expectation. -/
theorem sum_uniformRetentionExpectation {D : Type} (U : Multiset D) (K : Multiset C)
    (g : D → Multiset C → ℝ) :
    (U.map fun d => uniformRetentionExpectation K (g d)).sum =
      uniformRetentionExpectation K (fun T => (U.map fun d => g d T).sum) := by
  induction U using Multiset.induction_on with
  | empty => simp [uniformRetentionExpectation]
  | cons d U ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [uniformRetentionExpectation, Multiset.map_cons, Multiset.sum_cons, mul_add,
      Multiset.sum_map_add]

theorem uniformRetentionExpectation_mono (K : Multiset C)
    {f g : Multiset C → ℝ} (h : ∀ T ≤ K, f T ≤ g T) :
    uniformRetentionExpectation K f ≤ uniformRetentionExpectation K g := by
  unfold uniformRetentionExpectation
  apply Multiset.sum_map_le_sum_map
  intro T hT
  exact mul_le_mul_of_nonneg_left (h T (Multiset.mem_powerset.mp hT))
    (averagedRetentionWeight_nonneg K T zero_le_one le_rfl)

@[simp]
theorem uniformRetentionExpectation_const (K : Multiset C) (r : ℝ) :
    uniformRetentionExpectation K (fun _ => r) = r := by
  simp only [uniformRetentionExpectation, Multiset.sum_map_mul_right,
    averagedRetentionWeight_sum K one_pos, one_mul]

variable [DecidableEq C]

/-- Uniform-threshold averages of all forced-occurrence influences telescope to the
difference between the full-set and empty-set potentials. -/
theorem sum_uniformRetention_forced_diff (K : Multiset C) (h : Multiset C → ℝ) :
    (K.map fun c => uniformRetentionExpectation (K.erase c)
      (fun T => h (c ::ₘ T) - h T)).sum = h K - h 0 := by
  have hmean (c : C) :
      uniformRetentionExpectation (K.erase c) (fun T => h (c ::ₘ T) - h T) =
        ∫ p in (0 : ℝ)..1, retentionInfluence K h c p := by
    unfold uniformRetentionExpectation
    rw [sum_averagedRetentionWeight_mul (K.erase c).powerset (K.erase c) (fun S => S)
      (fun T => h (c ::ₘ T) - h T) 1]
    simp [retentionInfluence, retentionExpectation]
  simp_rw [hmean]
  rw [← integral_multiset_sum K (fun c => continuous_retentionInfluence K h c) 0 1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ =>
    hasDerivAt_retentionExpectation K h p) (by
      apply Continuous.intervalIntegrable
      exact continuous_sum_map K _ (continuous_retentionInfluence K h)),
    retentionExpectation_one_probability, retentionExpectation_zero_probability]

private theorem sum_weighted_marked_mem (I : Multiset C) (a : ℝ)
    (g : C → Multiset C → ℝ) :
    (I.map fun c => a * retentionExpectation (I.erase c) (fun S => g c (c ::ₘ S)) a).sum =
      retentionExpectation I (fun S => (S.map fun c => g c S).sum) a := by
  calc
    _ = (I.map fun c => ((I.erase c).powerset.map fun S =>
        retentionWeight I (c ::ₘ S) a * g c (c ::ₘ S)).sum).sum := by
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      unfold retentionExpectation
      rw [← Multiset.sum_map_mul_left]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro S _
      have hw : retentionWeight I (c ::ₘ S) a = a * retentionWeight (I.erase c) S a := by
        exact (congrArg (fun T => retentionWeight T (c ::ₘ S) a)
          (Multiset.cons_erase hc).symm).trans (retentionWeight_cons_right c _ S a)
      rw [hw, mul_assoc]
    _ = (I.powerset.map fun S => (S.map fun c => retentionWeight I S a * g c S).sum).sum := by
      rw [← sum_powerset_marked_mem I (fun c T =>
        retentionWeight I (c ::ₘ T) a * g c (c ::ₘ T))]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro S _
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      rw [Multiset.cons_erase hc]
    _ = _ := by
      unfold retentionExpectation
      simp only [Multiset.sum_map_mul_left]

private theorem sum_weighted_marked_notMem (I : Multiset C) (a : ℝ)
    (g : C → Multiset C → ℝ) :
    (1 - a) * (I.map fun c => retentionExpectation (I.erase c) (g c) a).sum =
      retentionExpectation I (fun S => ((I - S).map fun c => g c S).sum) a := by
  calc
    _ = (I.map fun c => ((I.erase c).powerset.map fun S =>
        retentionWeight I S a * g c S).sum).sum := by
      rw [← Multiset.sum_map_mul_left]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      unfold retentionExpectation
      rw [← Multiset.sum_map_mul_left]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro S hS
      have hw : retentionWeight I S a = (1 - a) * retentionWeight (I.erase c) S a :=
        (congrArg (fun T => retentionWeight T S a) (Multiset.cons_erase hc).symm).trans
          (retentionWeight_cons_left c (Multiset.mem_powerset.mp hS) a)
      rw [hw, mul_assoc]
    _ = (I.powerset.map fun S => ((I - S).map fun c => retentionWeight I S a * g c S).sum).sum :=
      (sum_powerset_marked_notMem I (fun c S => retentionWeight I S a * g c S)).symm
    _ = _ := by
      unfold retentionExpectation
      simp only [Multiset.sum_map_mul_left]

private theorem erase_complement (I S : Multiset C) (c : C) :
    (I - S).erase c = (I.erase c) - S := by
  rw [← Multiset.sub_cons, ← Multiset.sub_singleton, ← Multiset.sub_add_eq_sub_sub,
    add_comm S, Multiset.singleton_add]

variable {V : Type} [Fintype V]

/-- Average the two-step nested retention coupling over marked constraint occurrences.
The path term uses the fixed first-stage choices, while the pruning term is controlled
by the increase of a conditional potential. -/
theorem sum_wasserstein_nestedRetention_erase_le (I : Multiset C) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (μ : Multiset C → Multiset C → OutputLaw V)
    (pot : Multiset C → Multiset C → ℝ) (L P : ℝ)
    (hpath : ∀ E ≤ I, ∀ T ≤ I - E,
      (E.map fun c => wasserstein (μ E T) (μ (E.erase c) (c ::ₘ T))).sum ≤ L)
    (hprune : ∀ E ≤ I, ∀ c ∈ I - E, ∀ T ≤ (I - E).erase c,
      wasserstein (μ E (c ::ₘ T)) (μ E T) ≤ pot E (c ::ₘ T) - pot E T)
    (hrange : ∀ E ≤ I, pot E (I - E) - pot E 0 ≤ P) :
    (I.map fun c => wasserstein (nestedRetentionLaw I a ha ha'.le μ)
      (nestedRetentionLaw (I.erase c) a ha ha'.le μ)).sum ≤ L + P / (1 - a) := by
  let pCost (c : C) (E : Multiset C) := uniformRetentionExpectation (I - E)
    (fun T => wasserstein (μ E T) (μ (E.erase c) (c ::ₘ T)))
  let qCost (c : C) (E : Multiset C) := uniformRetentionExpectation ((I - E).erase c)
    (fun T => wasserstein (μ E (c ::ₘ T)) (μ E T))
  have hp :
      (I.map fun c => a * retentionExpectation (I.erase c) (fun S => pCost c (c ::ₘ S)) a).sum
        ≤ L := by
    rw [sum_weighted_marked_mem I a pCost, ← retentionExpectation_const I L a]
    apply retentionExpectation_mono ha ha'.le
    intro E hE
    simp only [pCost, sum_uniformRetentionExpectation]
    rw [← uniformRetentionExpectation_const (I - E) L]
    exact uniformRetentionExpectation_mono _ (hpath E hE)
  have hq :
      (I.map fun c => retentionExpectation (I.erase c) (qCost c) a).sum ≤ P / (1 - a) := by
    apply (le_div_iff₀ (sub_pos.mpr ha')).mpr
    rw [mul_comm, sum_weighted_marked_notMem I a qCost, ← retentionExpectation_const I P a]
    apply retentionExpectation_mono ha ha'.le
    intro E hE
    calc
      _ ≤ ((I - E).map fun c => uniformRetentionExpectation ((I - E).erase c)
          (fun T => pot E (c ::ₘ T) - pot E T)).sum := by
        apply Multiset.sum_map_le_sum_map
        intro c hc
        exact uniformRetentionExpectation_mono _ (hprune E hE c hc)
      _ = pot E (I - E) - pot E 0 := sum_uniformRetention_forced_diff _ _
      _ ≤ P := hrange E hE
  refine le_trans (Multiset.sum_map_le_sum_map (f := fun c => wasserstein
    (nestedRetentionLaw I a ha ha'.le μ) (nestedRetentionLaw (I.erase c) a ha ha'.le μ))
    (g := fun c => a * retentionExpectation (I.erase c) (fun S => pCost c (c ::ₘ S)) a +
      retentionExpectation (I.erase c) (qCost c) a) fun c hc => ?_) ?_
  · have h := wasserstein_nestedRetentionLaw_cons_le c (I.erase c) a ha ha'.le μ
    rw [Multiset.cons_erase hc] at h
    simpa only [pCost, qCost, Multiset.sub_cons, Multiset.erase_cons_head, erase_complement] using h
  · rw [Multiset.sum_map_add]
    exact add_le_add hp hq

end

end

end Papers.arxiv_2609_32357
