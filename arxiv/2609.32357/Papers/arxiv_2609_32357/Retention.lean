/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Mathlib.Data.Multiset.Powerset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Random constraint retention

The multiset powerset retains the multiplicities of subset choices. This lets
us analyze independent retention and its derivative without numbering identical
constraints. The scalar bounds are used in the Horn case in section 4.1.
-/

namespace Papers.arxiv_2609_32357

public section

variable {C : Type}

/-- The probability of a given set of retained occurrences at probability `p`. -/
@[expose] noncomputable def retentionWeight (I S : Multiset C) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (I.card - S.card)

/-- Expectation under independent retention of the occurrences in a multiset. -/
@[expose] noncomputable def retentionExpectation (I : Multiset C)
    (h : Multiset C → ℝ) (p : ℝ) : ℝ :=
  (I.powerset.map fun S => retentionWeight I S p * h S).sum

/-- Independent retention assigns nonnegative weights for probabilities in the unit interval. -/
theorem retentionWeight_nonneg (I S : Multiset C) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ retentionWeight I S p :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- The new occurrence is absent, contributing a factor of `1 - p`. -/
theorem retentionWeight_cons_left (c : C) {I S : Multiset C} (hS : S ≤ I) (p : ℝ) :
    retentionWeight (c ::ₘ I) S p = (1 - p) * retentionWeight I S p := by
  have hcard := Multiset.card_le_card hS
  have hsub : (c ::ₘ I).card - S.card = (I.card - S.card) + 1 := by
    rw [Multiset.card_cons]
    omega
  rw [retentionWeight, hsub, pow_succ, retentionWeight]
  ring

/-- The new occurrence is present, contributing a factor of `p`. -/
theorem retentionWeight_cons_right (c : C) (I S : Multiset C) (p : ℝ) :
    retentionWeight (c ::ₘ I) (c ::ₘ S) p = p * retentionWeight I S p := by
  simp only [retentionWeight, Multiset.card_cons, Nat.add_sub_add_right, pow_succ]
  ring

/-- The elementary law of total expectation for the first multiset occurrence. -/
theorem retentionExpectation_cons (c : C) (I : Multiset C) (h : Multiset C → ℝ) (p : ℝ) :
    retentionExpectation (c ::ₘ I) h p =
      (1 - p) * retentionExpectation I h p +
        p * retentionExpectation I (fun S => h (c ::ₘ S)) p := by
  simp only [retentionExpectation, Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, ← Multiset.sum_map_mul_left]
  congr 1
  · apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro S hS
    rw [retentionWeight_cons_left c (Multiset.mem_powerset.mp hS) p, mul_assoc]
  · apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro S _
    rw [retentionWeight_cons_right, mul_assoc]

@[simp]
theorem retentionExpectation_zero (h : Multiset C → ℝ) (p : ℝ) :
    retentionExpectation 0 h p = h 0 := by
  simp [retentionExpectation, retentionWeight]

/-- Retaining every occurrence recovers the original multiset. -/
@[simp]
theorem retentionExpectation_one_probability (I : Multiset C) (h : Multiset C → ℝ) :
    retentionExpectation I h 1 = h I := by
  induction I using Multiset.induction_on generalizing h with
  | empty => simp
  | cons a S ih => simp [retentionExpectation_cons, ih]

/-- Retaining no occurrences recovers the empty multiset. -/
@[simp]
theorem retentionExpectation_zero_probability (I : Multiset C) (h : Multiset C → ℝ) :
    retentionExpectation I h 0 = h 0 := by
  induction I using Multiset.induction_on generalizing h with
  | empty => simp
  | cons a S ih => simp [retentionExpectation_cons, ih]

/-- The independent-retention weights are normalized. -/
@[simp]
theorem retentionExpectation_const (I : Multiset C) (r p : ℝ) :
    retentionExpectation I (fun _ => r) p = r := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons a S ih => rw [retentionExpectation_cons, ih]; ring

private theorem retentionExpectation_sub (I : Multiset C) (f g : Multiset C → ℝ) (p : ℝ) :
    retentionExpectation I (fun S => f S - g S) p =
      retentionExpectation I f p - retentionExpectation I g p := by
  simp only [retentionExpectation, mul_sub, Multiset.sum_map_sub]

private theorem retentionExpectation_add (I : Multiset C) (f g : Multiset C → ℝ) (p : ℝ) :
    retentionExpectation I (fun S => f S + g S) p =
      retentionExpectation I f p + retentionExpectation I g p := by
  simp only [retentionExpectation, mul_add, Multiset.sum_map_add]

private theorem retentionExpectation_card (I : Multiset C) (p : ℝ) :
    retentionExpectation I (fun S => S.card) p = p * I.card := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons a I ih =>
    rw [retentionExpectation_cons, ih]
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [retentionExpectation_add, ih, retentionExpectation_const]
    ring

/-- The expected number of missing occurrences under independent retention. -/
theorem retentionExpectation_missing (I : Multiset C) (p : ℝ) :
    retentionExpectation I (fun S => (I.card : ℝ) - S.card) p = (1 - p) * I.card := by
  rw [retentionExpectation_sub, retentionExpectation_const, retentionExpectation_card]
  ring

/-- The expected difference between forcing one occurrence present and forcing it absent. -/
@[expose] noncomputable def retentionInfluence [DecidableEq C] (I : Multiset C)
    (h : Multiset C → ℝ)
    (c : C) (p : ℝ) : ℝ :=
  retentionExpectation (I.erase c) (fun S => h (c ::ₘ S) - h S) p

/-- Differentiating the expectation yields the sum of all the occurrence influences. -/
theorem hasDerivAt_retentionExpectation [DecidableEq C] (I : Multiset C)
    (h : Multiset C → ℝ) (p : ℝ) :
    HasDerivAt (retentionExpectation I h) ((I.map fun c => retentionInfluence I h c p).sum) p := by
  induction I using Multiset.induction_on generalizing h with
  | empty =>
    have he : retentionExpectation 0 h = fun _ => h 0 := funext (retentionExpectation_zero h)
    rw [he, Multiset.map_zero, Multiset.sum_zero]
    exact hasDerivAt_const p (h 0)
  | cons a I ih =>
    have hone : HasDerivAt (fun q : ℝ => 1 - q) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    let g (S : Multiset C) := h (a ::ₘ S)
    have hdiff := (hone.fun_mul (ih h)).fun_add ((hasDerivAt_id p).fun_mul (ih g))
    have hrest : (I.map fun c => retentionInfluence (a ::ₘ I) h c p).sum =
        (1 - p) * (I.map fun c => retentionInfluence I h c p).sum +
          p * (I.map fun c => retentionInfluence I g c p).sum := by
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      simp only [retentionInfluence, Multiset.erase_cons_tail_of_mem hc, retentionExpectation_cons]
      congr 2
      apply congrArg (fun f => retentionExpectation (I.erase c) f p)
      funext S
      rw [Multiset.cons_swap c a]
    convert hdiff using 1
    · funext q
      exact retentionExpectation_cons a I h q
    · simp only [Multiset.map_cons, Multiset.sum_cons, hrest, id_eq]
      have ha : retentionInfluence (a ::ₘ I) h a p =
          retentionExpectation I g p - retentionExpectation I h p := by
        simp only [retentionInfluence, Multiset.erase_cons_head, retentionExpectation_sub, g]
      rw [ha]
      ring

/-- A sum of continuous functions over a finite multiset is continuous. -/
theorem continuous_sum_map {ι : Type} (S : Multiset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun p => (S.map fun i => f i p).sum) := by
  induction S using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.sum_zero] using continuous_const (y := (0 : ℝ))
  | cons i S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    fun_prop

/-- Integrate a finite sum indexed by multiset occurrences term by term. -/
theorem integral_multiset_sum {ι : Type} (S : Multiset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (a b : ℝ) :
    (∫ p in a..b, (S.map fun i => f i p).sum) =
      (S.map fun i => ∫ p in a..b, f i p).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [intervalIntegral.integral_add ((hf i).intervalIntegrable _ _)
      ((continuous_sum_map S f hf).intervalIntegrable _ _), ih]

/-- The scalar retention weights vary continuously with the retention probability. -/
theorem continuous_retentionWeight (I S : Multiset C) : Continuous (retentionWeight I S) := by
  unfold retentionWeight
  fun_prop

private theorem continuous_retentionExpectation (I : Multiset C) (h : Multiset C → ℝ) :
    Continuous (retentionExpectation I h) := by
  apply continuous_sum_map
  intro S
  unfold retentionWeight
  fun_prop

/-- Occurrence influences are continuous in the retention probability. -/
theorem continuous_retentionInfluence [DecidableEq C] (I : Multiset C)
    (h : Multiset C → ℝ) (c : C) : Continuous (retentionInfluence I h c) :=
  continuous_retentionExpectation _ _

/-- Monotone statistics have nonnegative influence. -/
theorem retentionInfluence_nonneg [DecidableEq C] (I : Multiset C) {h : Multiset C → ℝ}
    (hh : Monotone h) (c : C) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ retentionInfluence I h c p := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨S, _, rfl⟩ := Multiset.mem_map.mp hr
  exact mul_nonneg (retentionWeight_nonneg _ _ hp hp')
    (sub_nonneg.mpr (hh (Multiset.le_cons_self _ _)))

/-- The expectation lies above the empty-set value for monotone statistics. -/
theorem le_retentionExpectation (I : Multiset C) {h : Multiset C → ℝ}
    (hh : Monotone h) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    h 0 ≤ retentionExpectation I h p := by
  rw [← retentionExpectation_const I (h 0) p]
  unfold retentionExpectation
  apply Multiset.sum_map_le_sum_map
  intro S _
  exact mul_le_mul_of_nonneg_left (hh (Multiset.zero_le _)) (retentionWeight_nonneg _ _ hp hp')

/-- The integrated deletion influence is bounded by the full increase of the statistic. -/
theorem integral_retentionInfluence_le [DecidableEq C] (I : Multiset C) {h : Multiset C → ℝ}
    (hh : Monotone h) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (∫ p in (1 - ε)..1, (I.map fun c => p * retentionInfluence I h c p).sum) ≤ h I - h 0 := by
  have hcont := continuous_sum_map I (fun c => retentionInfluence I h c)
    (continuous_retentionInfluence I h)
  have hcont' := continuous_sum_map I (fun c p => p * retentionInfluence I h c p)
    (fun c => continuous_id.mul (continuous_retentionInfluence I h c))
  calc
    _ ≤ ∫ p in (1 - ε)..1, (I.map fun c => retentionInfluence I h c p).sum := by
      apply intervalIntegral.integral_mono_on (sub_le_self _ hε)
        (hcont'.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      intro p hp
      apply Multiset.sum_map_le_sum_map
      intro c _
      exact mul_le_of_le_one_left
        (retentionInfluence_nonneg I hh c ((sub_nonneg.mpr hε').trans hp.1) hp.2) hp.2
    _ = h I - retentionExpectation I h (1 - ε) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun p _ => hasDerivAt_retentionExpectation I h p) (hcont.intervalIntegrable _ _),
        retentionExpectation_one_probability]
    _ ≤ h I - h 0 := sub_le_sub_left
      (le_retentionExpectation I hh (sub_nonneg.mpr hε') (sub_le_self _ hε)) _

/-- A retention weight averaged over a uniform threshold in `[1 - ε, 1]`. -/
noncomputable def averagedRetentionWeight (ε : ℝ) (I S : Multiset C) : ℝ :=
  ε⁻¹ * ∫ p in (1 - ε)..1, retentionWeight I S p

/-- Integrating the retention probability leaves a nonnegative weight. -/
theorem averagedRetentionWeight_nonneg (I S : Multiset C) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) : 0 ≤ averagedRetentionWeight ε I S := by
  apply mul_nonneg (inv_nonneg.mpr hε)
  exact intervalIntegral.integral_nonneg (sub_le_self _ hε) (fun _ hp =>
    retentionWeight_nonneg _ _ ((sub_nonneg.mpr hε').trans hp.1) hp.2)

/-- Uniformly averaged retention weights still sum to one. -/
theorem averagedRetentionWeight_sum (I : Multiset C) {ε : ℝ} (hε : 0 < ε) :
    (I.powerset.map (averagedRetentionWeight ε I)).sum = 1 := by
  unfold averagedRetentionWeight
  rw [Multiset.sum_map_mul_left, ← integral_multiset_sum I.powerset
    (fun S => continuous_retentionWeight I S)]
  have he (p : ℝ) : (I.powerset.map fun S => retentionWeight I S p).sum = 1 := by
    simpa only [retentionExpectation, mul_one] using retentionExpectation_const I 1 p
  simp_rw [he]
  simp [intervalIntegral.integral_const, inv_mul_cancel₀ hε.ne']

/-- Integrating the two possible choices for one occurrence yields the smaller-instance weight. -/
theorem averagedRetentionWeight_cons_add (c : C) {I S : Multiset C} (hS : S ≤ I) (ε : ℝ) :
    averagedRetentionWeight ε (c ::ₘ I) S + averagedRetentionWeight ε (c ::ₘ I) (c ::ₘ S) =
      averagedRetentionWeight ε I S := by
  simp only [averagedRetentionWeight, ← mul_add]
  rw [← intervalIntegral.integral_add ((continuous_retentionWeight _ _).intervalIntegrable _ _)
    ((continuous_retentionWeight _ _).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  change retentionWeight (c ::ₘ I) S p + retentionWeight (c ::ₘ I) (c ::ₘ S) p =
    retentionWeight I S p
  rw [retentionWeight_cons_left c hS, retentionWeight_cons_right]
  ring

/-- At `ε = 1`, a single occurrence is retained and removed with equal probability. -/
theorem averagedRetentionWeight_singleton (c : C) :
    averagedRetentionWeight 1 {c} {c} = 1 / 2 ∧
      averagedRetentionWeight 1 ({c} : Multiset C) 0 = 1 / 2 := by
  have hfull : averagedRetentionWeight 1 {c} {c} = 1 / 2 := by
    norm_num [averagedRetentionWeight, retentionWeight, integral_id]
  have hzero : averagedRetentionWeight 1 (0 : Multiset C) 0 = 1 := by
    norm_num [averagedRetentionWeight, retentionWeight, intervalIntegral.integral_const]
  refine ⟨hfull, ?_⟩
  have hpair := averagedRetentionWeight_cons_add c (I := 0) (S := 0) le_rfl 1
  rw [Multiset.cons_zero, hfull, hzero] at hpair
  linarith

/-- Exchange the uniform threshold average with an occurrence-indexed expectation. -/
theorem sum_averagedRetentionWeight_mul {ι : Type} (choices : Multiset ι) (I : Multiset C)
    (retained : ι → Multiset C) (h : ι → ℝ) (ε : ℝ) :
    (choices.map fun S => averagedRetentionWeight ε I (retained S) * h S).sum =
      ε⁻¹ * ∫ p in (1 - ε)..1,
        (choices.map fun S => retentionWeight I (retained S) p * h S).sum := by
  simp_rw [averagedRetentionWeight, mul_assoc, ← intervalIntegral.integral_mul_const,
    Multiset.sum_map_mul_left]
  rw [integral_multiset_sum choices
    (f := fun S p => retentionWeight I (retained S) p * h S) (fun S => by
      have hc := continuous_retentionWeight I (retained S)
      fun_prop)]

/-- The paired assignment cost at one deletion is the integral of its influence weighted by
the probability that the occurrence was retained. -/
theorem averagedRetention_cons_diff [DecidableEq C] (I : Multiset C) (c : C) (hc : c ∈ I)
    (ε : ℝ) (h : Multiset C → ℝ) :
    ((I.erase c).powerset.map fun S =>
      averagedRetentionWeight ε I (c ::ₘ S) * (h (c ::ₘ S) - h S)).sum =
        ε⁻¹ * ∫ p in (1 - ε)..1, p * retentionInfluence I h c p := by
  rw [sum_averagedRetentionWeight_mul (I.erase c).powerset I (fun S => c ::ₘ S)
    (fun S => h (c ::ₘ S) - h S)]
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  change ((I.erase c).powerset.map fun S =>
      retentionWeight I (c ::ₘ S) p * (h (c ::ₘ S) - h S)).sum =
        p * retentionInfluence I h c p
  simp only [retentionInfluence, retentionExpectation, ← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro S _
  have hsplit := retentionWeight_cons_right c (I.erase c) S p
  rw [Multiset.cons_erase hc] at hsplit
  rw [hsplit, mul_assoc]

/-- Sum integrals of retention influences by integrating their sum. -/
theorem integral_sum_retentionInfluence [DecidableEq C] (I : Multiset C)
    (h : Multiset C → ℝ) (ε : ℝ) :
    (I.map fun c => ∫ p in (1 - ε)..1, p * retentionInfluence I h c p).sum =
      ∫ p in (1 - ε)..1, (I.map fun c => p * retentionInfluence I h c p).sum := by
  symm
  apply integral_multiset_sum I (f := fun c p => p * retentionInfluence I h c p)
  intro c
  have hc := continuous_retentionInfluence I h c
  fun_prop

/-- Averaged retention omits at most an `ε` fraction of occurrences in expectation. -/
theorem sum_averagedRetentionWeight_missing_le (I : Multiset C) {ε : ℝ}
    (hε : 0 < ε) :
    (I.powerset.map fun S => averagedRetentionWeight ε I S * ((I.card : ℝ) - S.card)).sum ≤
      ε * I.card := by
  rw [sum_averagedRetentionWeight_mul I.powerset I (fun S => S)
    (fun S => (I.card : ℝ) - S.card)]
  have he (p : ℝ) :
      (I.powerset.map fun S => retentionWeight I S p * ((I.card : ℝ) - S.card)).sum =
        (1 - p) * I.card := retentionExpectation_missing I p
  simp_rw [he]
  have hbound : (∫ p in (1 - ε)..1, (1 - p) * (I.card : ℝ)) ≤
      ∫ _ in (1 - ε)..1, ε * (I.card : ℝ) := by
    have hc : Continuous (fun p : ℝ => (1 - p) * (I.card : ℝ)) := by fun_prop
    apply intervalIntegral.integral_mono_on (sub_le_self _ hε.le)
      (hc.intervalIntegrable _ _) intervalIntegrable_const
    intro p hp
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [hp.1]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hε.le)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

end

end Papers.arxiv_2609_32357
