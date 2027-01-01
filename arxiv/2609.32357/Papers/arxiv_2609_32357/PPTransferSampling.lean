/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LawTransfer
public import Papers.arxiv_2609_32357.Retention
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent constraint deletion for the pp reduction

The sampling law counts a separate coin for every multiset occurrence. Removing a gadget
amounts to making each of its retention coins absent. In particular the accounting applies
when atoms of the same or different gadgets instantiate to identical constraints.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory TauCeti
open scoped BigOperators ENNReal

variable {C V : Type} [Fintype V]

private theorem law_eq_of_measure_eq {μ ν : OutputLaw V} (h : μ.measure = ν.measure) :
    μ = ν :=
  WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h)

/-- `ENNReal.ofReal` commutes with a multiset sum of nonnegative terms. -/
theorem ofReal_sum_map {T : Type} (S : Multiset T) (f : T → ℝ)
    (h : ∀ i ∈ S, 0 ≤ f i) :
    ENNReal.ofReal (S.map f).sum = (S.map fun i => ENNReal.ofReal (f i)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have hS : ∀ i ∈ S, 0 ≤ f i := fun i hi => h i (Multiset.mem_cons_of_mem hi)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ENNReal.ofReal_add (h a (Multiset.mem_cons_self _ _))
      (Multiset.sum_nonneg fun r hr => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hr
        exact hS i hi), ih hS]

private theorem retentionWeights_normalized (I : Multiset C) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (I.powerset.map fun S => ENNReal.ofReal (retentionWeight I S p)).sum = 1 := by
  rw [← ofReal_sum_map _ _ (fun _ _ => retentionWeight_nonneg _ _ hp hp')]
  have h : (I.powerset.map fun S => retentionWeight I S p).sum = 1 := by
    simpa only [retentionExpectation, mul_one] using retentionExpectation_const I 1 p
  rw [h, ENNReal.ofReal_one]

/-- The output law after independent retention of each occurrence with probability `p`. -/
def retainedLaw (I : Multiset C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ : Multiset C → OutputLaw V) : OutputLaw V :=
  OutputLaw.multisetMixture I.powerset (fun S => ENNReal.ofReal (retentionWeight I S p))
    (retentionWeights_normalized I hp hp') μ

theorem measure_retainedLaw (I : Multiset C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ : Multiset C → OutputLaw V) :
    (retainedLaw I p hp hp' μ).measure = (I.powerset.map fun S =>
      ENNReal.ofReal (retentionWeight I S p) • (μ S).measure).sum := by
  rw [retainedLaw, OutputLaw.measure_multisetMixture]

theorem integral_retainedLaw (I : Multiset C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ : Multiset C → OutputLaw V) (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(retainedLaw I p hp hp' μ).measure) =
      retentionExpectation I (fun S => ∫ x, f x ∂(μ S).measure) p := by
  simp only [retainedLaw, OutputLaw.integral_multisetMixture, retentionExpectation,
    ENNReal.toReal_ofReal (retentionWeight_nonneg _ _ hp hp')]

theorem wasserstein_retainedLaw_le (I : Multiset C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ ν : Multiset C → OutputLaw V) :
    wasserstein (retainedLaw I p hp hp' μ) (retainedLaw I p hp hp' ν) ≤
      retentionExpectation I (fun S => wasserstein (μ S) (ν S)) p := by
  simpa only [retainedLaw, retentionExpectation,
    ENNReal.toReal_ofReal (retentionWeight_nonneg _ _ hp hp')] using
    wasserstein_multisetMixture_le I.powerset
      (fun S => ENNReal.ofReal (retentionWeight I S p))
      (retentionWeights_normalized I hp hp') μ ν

theorem retentionExpectation_mono {I : Multiset C} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Multiset C → ℝ} (h : ∀ S ≤ I, f S ≤ g S) :
    retentionExpectation I f p ≤ retentionExpectation I g p := by
  unfold retentionExpectation
  apply Multiset.sum_map_le_sum_map
  intro S hS
  exact mul_le_mul_of_nonneg_left (h _ (Multiset.mem_powerset.mp hS))
    (retentionWeight_nonneg _ _ hp hp')

theorem retentionExpectation_nonnegative (I : Multiset C) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : Multiset C → ℝ} (h : ∀ S ≤ I, 0 ≤ f S) : 0 ≤ retentionExpectation I f p := by
  simpa only [retentionExpectation_const] using
    retentionExpectation_mono hp hp' (I := I) (f := fun _ => 0) h

theorem retentionExpectation_add_fun (I : Multiset C) (f g : Multiset C → ℝ) (p : ℝ) :
    retentionExpectation I (fun S => f S + g S) p =
      retentionExpectation I f p + retentionExpectation I g p := by
  simp only [retentionExpectation, mul_add, Multiset.sum_map_add]

theorem retentionExpectation_mul_const (I : Multiset C) (f : Multiset C → ℝ) (q p : ℝ) :
    retentionExpectation I (fun S => q * f S) p = q * retentionExpectation I f p := by
  simp only [retentionExpectation, mul_left_comm _ q, ← Multiset.sum_map_mul_left]

private def coinWeight (p : ℝ) (b : Bool) : ℝ≥0∞ := ENNReal.ofReal (if b then p else 1 - p)

private theorem coinWeight_sum (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ b : Bool, coinWeight p b) = 1 := by
  rw [Fintype.sum_bool]
  simp [coinWeight, ← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')]

/-- Choose the first law with probability `1-p` and the second with probability `p`. -/
def coinMixture (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ ν : OutputLaw V) : OutputLaw V :=
  OutputLaw.mixture (coinWeight p) (coinWeight_sum p hp hp') (fun b => if b then ν else μ)

/-- Expand the two weights of a Bernoulli mixture of laws. -/
theorem measure_coinMixture (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (μ ν : OutputLaw V) :
    (coinMixture p hp hp' μ ν).measure =
      ENNReal.ofReal (1 - p) • μ.measure + ENNReal.ofReal p • ν.measure := by
  rw [coinMixture, OutputLaw.measure_mixture, Fintype.sum_bool]
  simp [coinWeight, add_comm]

/-- The same Bernoulli choice couples two mixtures, followed by a coupling of each pair. -/
theorem wasserstein_coinMixtures_le (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ₀ μ₁ ν₀ ν₁ : OutputLaw V) :
    wasserstein (coinMixture p hp hp' μ₀ μ₁) (coinMixture p hp hp' ν₀ ν₁) ≤
      (1 - p) * wasserstein μ₀ ν₀ + p * wasserstein μ₁ ν₁ := by
  simpa [coinMixture, Fintype.sum_bool, coinWeight, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp'), add_comm] using
    wasserstein_mixture_le (coinWeight p) (coinWeight_sum p hp hp')
      (fun b => if b then μ₁ else μ₀) (fun b => if b then ν₁ else ν₀)

private theorem wasserstein_coinMixture_le (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ ν : OutputLaw V) :
    wasserstein (coinMixture p hp hp' μ ν) μ ≤ p * wasserstein ν μ := by
  have hμ : coinMixture p hp hp' μ μ = μ := by
    apply law_eq_of_measure_eq
    rw [measure_coinMixture, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp]
    simp
  conv_lhs => arg 2; rw [← hμ]
  simpa [coinMixture, Fintype.sum_bool, coinWeight, ENNReal.toReal_ofReal hp] using
    wasserstein_mixture_le (coinWeight p) (coinWeight_sum p hp hp')
      (fun b => if b then ν else μ) (fun b => if b then μ else μ)

/-- Sample the retained tail and draw a fresh retention coin for the first occurrence. -/
theorem retainedLaw_cons (c : C) (I : Multiset C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ : Multiset C → OutputLaw V) : retainedLaw (c ::ₘ I) p hp hp' μ =
      retainedLaw I p hp hp' (fun S => coinMixture p hp hp' (μ S) (μ (c ::ₘ S))) := by
  apply law_eq_of_measure_eq
  simp only [measure_retainedLaw, Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, measure_coinMixture, smul_add, ← Multiset.sum_map_add]
  congr 1
  apply Multiset.map_congr rfl
  intro S hS
  rw [retentionWeight_cons_left c (Multiset.mem_powerset.mp hS), retentionWeight_cons_right,
    ENNReal.ofReal_mul (sub_nonneg.mpr hp'), ENNReal.ofReal_mul hp, smul_smul, smul_smul,
    mul_comm (ENNReal.ofReal (1 - p)), mul_comm (ENNReal.ofReal p)]

theorem wasserstein_retainedLaw_cons_le (c : C) (I : Multiset C) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (μ : Multiset C → OutputLaw V) :
    wasserstein (retainedLaw (c ::ₘ I) p hp hp' μ) (retainedLaw I p hp hp' μ) ≤
      p * retentionExpectation I (fun S => wasserstein (μ (c ::ₘ S)) (μ S)) p := by
  rw [retainedLaw_cons, ← retentionExpectation_mul_const]
  exact (wasserstein_retainedLaw_le I p hp hp' _ μ).trans <|
    retentionExpectation_mono hp hp' (fun S _ => wasserstein_coinMixture_le p hp hp' _ _)

/-- Expected deletion costs summed over the realized subinstance equal the sum of the
contributions from individual retained occurrences. -/
theorem retentionExpectation_deletionSum [DecidableEq C] (I : Multiset C)
    (q : C → Multiset C → ℝ) (p : ℝ) :
    retentionExpectation I (fun S => (S.map fun c => q c (S.erase c)).sum) p =
      (I.map fun c => p * retentionExpectation (I.erase c) (q c) p).sum := by
  induction I using Multiset.induction_on generalizing q with
  | empty => simp
  | cons a I ih =>
    have hsum (S : Multiset C) :
        ((a ::ₘ S).map fun c => q c ((a ::ₘ S).erase c)).sum =
          q a S + (S.map fun c => q c (a ::ₘ S.erase c)).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
      congr 1
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      rw [Multiset.erase_cons_tail_of_mem hc]
    rw [retentionExpectation_cons]
    simp_rw [hsum, retentionExpectation_add_fun, ih]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    have htail : (I.map fun c => p * retentionExpectation ((a ::ₘ I).erase c) (q c) p).sum =
        (1 - p) * (I.map fun c => p * retentionExpectation (I.erase c) (q c) p).sum +
          p * (I.map fun c => p * retentionExpectation (I.erase c)
            (fun S => q c (a ::ₘ S)) p).sum := by
      simp only [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      rw [Multiset.erase_cons_tail_of_mem hc, retentionExpectation_cons]
      ring
    rw [htail, ih (fun c S => q c (a ::ₘ S))]
    ring

/-- The contribution of an occurrence to the expected deletion sum. The factor `p` is the
probability that this occurrence is present in the sampled subinstance. -/
def retentionDeletionCost [DecidableEq C] (I : Multiset C) (μ : Multiset C → OutputLaw V)
    (p : ℝ) (c : C) : ℝ :=
  p * retentionExpectation (I.erase c) (fun S => wasserstein (μ (c ::ₘ S)) (μ S)) p

theorem retentionDeletionCost_nonneg [DecidableEq C] (I : Multiset C)
    (μ : Multiset C → OutputLaw V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (c : C) :
    0 ≤ retentionDeletionCost I μ p c :=
  mul_nonneg hp (retentionExpectation_nonnegative _ hp hp' (fun _ _ => wasserstein_nonneg _ _))

theorem sum_retentionDeletionCost_eq [DecidableEq C] (I : Multiset C)
    (μ : Multiset C → OutputLaw V) (p : ℝ) :
    (I.map (retentionDeletionCost I μ p)).sum = retentionExpectation I
      (fun S => (S.map fun c => wasserstein (μ S) (μ (S.erase c))).sum) p := by
  unfold retentionDeletionCost
  rw [← retentionExpectation_deletionSum I (fun c S => wasserstein (μ (c ::ₘ S)) (μ S)) p]
  unfold retentionExpectation
  apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro S _
  congr 1
  apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro c hc
  rw [Multiset.cons_erase hc]

private theorem retentionDeletionCost_cons_ge [DecidableEq C] (a : C) (I : Multiset C)
    (μ : Multiset C → OutputLaw V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {c : C} (hc : c ∈ I) :
    (1 - p) * retentionDeletionCost I μ p c ≤ retentionDeletionCost (a ::ₘ I) μ p c := by
  rw [retentionDeletionCost, retentionDeletionCost, Multiset.erase_cons_tail_of_mem hc,
    retentionExpectation_cons]
  have h := retentionExpectation_nonnegative (I.erase c) hp hp'
    (f := fun S => wasserstein (μ (c ::ₘ a ::ₘ S)) (μ (a ::ₘ S)))
    (fun _ _ => wasserstein_nonneg _ _)
  linarith only [mul_nonneg hp (mul_nonneg hp h)]

/-- The cost of deleting a whole replacement block is controlled by the sum of the
single-occurrence contributions. At each step forcing another coin absent costs a factor
`(1 - p)⁻¹` in the bound. -/
theorem wasserstein_retainedLaw_removeBlock [DecidableEq C] (G R : Multiset C)
    (μ : Multiset C → OutputLaw V) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    wasserstein (retainedLaw (G + R) p hp hp'.le μ) (retainedLaw R p hp hp'.le μ) ≤
      ((1 - p)⁻¹) ^ (G.card - 1) * (G.map (retentionDeletionCost (G + R) μ p)).sum := by
  let η := 1 - p
  have hη : 0 < η := sub_pos.mpr hp'
  have hinv : 1 ≤ η⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hη, one_mul]; linarith [hp]
  induction G using Multiset.induction_on with
  | empty => simp
  | cons a G ih =>
    let E := G + R
    let cost := retentionDeletionCost (a ::ₘ E) μ p
    have hfirst :
        wasserstein (retainedLaw (a ::ₘ E) p hp hp'.le μ) (retainedLaw E p hp hp'.le μ) ≤
          cost a := by
      simpa only [cost, retentionDeletionCost, Multiset.erase_cons_head] using
        wasserstein_retainedLaw_cons_le a E p hp hp'.le μ
    rw [Multiset.cons_add]
    change wasserstein (retainedLaw (a ::ₘ E) p hp hp'.le μ)
        (retainedLaw R p hp hp'.le μ) ≤
      η⁻¹ ^ ((a ::ₘ G).card - 1) * ((a ::ₘ G).map cost).sum
    rw [Multiset.card_cons, Nat.add_sub_cancel, Multiset.map_cons, Multiset.sum_cons]
    by_cases hG : G = 0
    · simpa [hG, E] using hfirst
    have hcard : 0 < G.card := Multiset.card_pos.mpr hG
    have hnext : (G.card - 1) + 1 = G.card := by omega
    have hsum : (G.map (retentionDeletionCost E μ p)).sum ≤ η⁻¹ * (G.map cost).sum := by
      rw [← Multiset.sum_map_mul_left]
      apply Multiset.sum_map_le_sum_map
      intro c hc
      have h := retentionDeletionCost_cons_ge a E μ hp hp'.le (Multiset.mem_add.mpr (.inl hc))
      change η * retentionDeletionCost E μ p c ≤ cost c at h
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using h)
    have hsecond : wasserstein (retainedLaw E p hp hp'.le μ) (retainedLaw R p hp hp'.le μ) ≤
        η⁻¹ ^ G.card * (G.map cost).sum := by
      calc
        _ ≤ η⁻¹ ^ (G.card - 1) * (G.map (retentionDeletionCost E μ p)).sum := ih
        _ ≤ η⁻¹ ^ (G.card - 1) * (η⁻¹ * (G.map cost).sum) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg (inv_nonneg.mpr hη.le) _)
        _ = _ := by rw [← mul_assoc, ← pow_succ, hnext]
    calc
      _ ≤ wasserstein (retainedLaw (a ::ₘ E) p hp hp'.le μ) (retainedLaw E p hp hp'.le μ) +
          wasserstein (retainedLaw E p hp hp'.le μ) (retainedLaw R p hp hp'.le μ) :=
        wasserstein_triangle _ _ _
      _ ≤ cost a + η⁻¹ ^ G.card * (G.map cost).sum := add_le_add hfirst hsecond
      _ ≤ η⁻¹ ^ G.card * (cost a + (G.map cost).sum) := by
        rw [mul_add]
        exact add_le_add_left (le_mul_of_one_le_left
          (retentionDeletionCost_nonneg _ _ hp hp'.le _) (one_le_pow₀ hinv)) _

end

end

end Papers.arxiv_2609_32357
