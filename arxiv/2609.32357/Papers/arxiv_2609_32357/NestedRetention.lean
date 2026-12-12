/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Retention
public import Papers.arxiv_2609_32357.LawTransfer
import Mathlib.Tactic

/-!
# Two nested retention stages

First retain each occurrence independently at a fixed threshold. Conditional on this
first set, choose the second set from the complement using a uniform threshold.
The nested weights are the exact marginal probabilities of the two retained multisets.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open scoped ENNReal

variable {C : Type} [DecidableEq C]

/-- Sum over all retained subsets with a marked retained occurrence, or equivalently
mark the occurrence first and sum over subsets of the remaining multiset. -/
theorem sum_powerset_marked_mem {R : Type} [AddCommMonoid R] (I : Multiset C)
    (f : C → Multiset C → R) :
    (I.powerset.map fun S => (S.map fun c => f c (S.erase c)).sum).sum =
      (I.map fun c => ((I.erase c).powerset.map (f c)).sum).sum := by
  induction I using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a I ih =>
    have hleft :
        (I.powerset.map fun S => ((a ::ₘ S).map fun c => f c ((a ::ₘ S).erase c)).sum).sum =
          (I.powerset.map (f a)).sum +
            (I.powerset.map fun S => (S.map fun c => f c (a ::ₘ S.erase c)).sum).sum := by
      rw [← Multiset.sum_map_add]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro S _
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
      congr 1
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      rw [Multiset.erase_cons_tail_of_mem hc]
    have hright :
        (I.map fun c => (((a ::ₘ I).erase c).powerset.map (f c)).sum).sum =
          (I.map fun c => ((I.erase c).powerset.map (f c)).sum).sum +
            (I.map fun c => ((I.erase c).powerset.map fun S => f c (a ::ₘ S)).sum).sum := by
      rw [← Multiset.sum_map_add]
      apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
      intro c hc
      rw [Multiset.erase_cons_tail_of_mem hc, Multiset.powerset_cons, Multiset.map_add,
        Multiset.sum_add, Multiset.map_map]
      rfl
    simp only [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head] at hleft
    rw [hleft, hright, ih f, ih (fun c S => f c (a ::ₘ S))]
    abel

/-- Complementing a retained multiset just permutes the occurrence subsets. -/
theorem map_powerset_complement (I : Multiset C) :
    I.powerset.map (fun S => I - S) = I.powerset := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons a I ih =>
    simp only [Multiset.powerset_cons, Multiset.map_add, Multiset.map_map, Function.comp_def]
    have h₁ : I.powerset.map (fun S => a ::ₘ I - S) =
        (I.powerset.map (fun S => I - S)).map (Multiset.cons a) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro S hS
      exact Multiset.cons_sub_of_le a (Multiset.mem_powerset.mp hS)
    have h₂ : I.powerset.map (fun S => a ::ₘ I - a ::ₘ S) = I.powerset.map (fun S => I - S) := by
      apply Multiset.map_congr rfl
      intro S _
      simp [Multiset.sub_cons]
    rw [h₁, h₂, ih, add_comm]

/-- Sum over all retained subsets with a marked omitted occurrence. -/
theorem sum_powerset_marked_notMem {R : Type} [AddCommMonoid R] (I : Multiset C)
    (f : C → Multiset C → R) :
    (I.powerset.map fun S => ((I - S).map fun c => f c S).sum).sum =
      (I.map fun c => ((I.erase c).powerset.map (f c)).sum).sum := by
  let g (S : Multiset C) := (S.map fun c => f c (I - S)).sum
  have he : (I.powerset.map fun S => ((I - S).map fun c => f c S).sum).sum =
      ((I.powerset.map fun S => I - S).map g).sum := by
    rw [Multiset.map_map]
    apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro S hS
    simp [g, tsub_tsub_cancel_of_le (Multiset.mem_powerset.mp hS)]
  rw [he, map_powerset_complement]
  have hL : (I.powerset.map g).sum =
      (I.powerset.map fun S => (S.map fun c => f c (I - (c ::ₘ S.erase c))).sum).sum := by
    apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro S _
    apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro c hc
    rw [Multiset.cons_erase hc]
  rw [hL, sum_powerset_marked_mem I (fun c S => f c (I - (c ::ₘ S)))]
  apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro c _
  simp only [Multiset.sub_cons]
  conv_rhs => rw [← map_powerset_complement (I.erase c), Multiset.map_map]
  rfl

/-- The multiset of the possible first retained set and additionally retained set. -/
def nestedChoices (I : Multiset C) : Multiset (Multiset C × Multiset C) :=
  I.powerset.bind fun S => (I - S).powerset.map fun T => (S, T)

/-- Joint probabilities of the first and additionally retained sets. -/
def nestedWeight (I : Multiset C) (a : ℝ) (P : Multiset C × Multiset C) : ℝ :=
  retentionWeight I P.1 a * averagedRetentionWeight 1 (I - P.1) P.2

theorem nestedWeight_nonneg (I : Multiset C) {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1)
    (P : Multiset C × Multiset C) : 0 ≤ nestedWeight I a P :=
  mul_nonneg (retentionWeight_nonneg _ _ h₀ h₁)
    (averagedRetentionWeight_nonneg _ _ zero_le_one le_rfl)

theorem mem_nestedChoices {I : Multiset C} {S T : Multiset C} :
    (S, T) ∈ nestedChoices I ↔ S ≤ I ∧ T ≤ I - S := by
  simp [nestedChoices, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_powerset]

/-- The two nested sets are always contained in the original instance. -/
theorem nestedChoices_le {I : Multiset C} {P : Multiset C × Multiset C}
    (hP : P ∈ nestedChoices I) :
    P.1 ≤ P.1 + P.2 ∧ P.1 + P.2 ≤ I := by
  rcases P with ⟨S, T⟩
  obtain ⟨hS, hT⟩ := mem_nestedChoices.mp hP
  refine ⟨le_self_add, ?_⟩
  calc
    S + T ≤ S + (I - S) := add_le_add_right hT S
    _ = I := by rw [add_comm, Multiset.add_sub_cancel hS]

/-- Sum over nested choices by conditioning on the first retained submultiset. -/
theorem nestedExpectation_eq (I : Multiset C) (a : ℝ)
    (f : Multiset C → Multiset C → ℝ) :
    ((nestedChoices I).map fun P => nestedWeight I a P * f P.1 P.2).sum =
      retentionExpectation I (fun S => ((I - S).powerset.map fun T =>
        averagedRetentionWeight 1 (I - S) T * f S T).sum) a := by
  unfold nestedChoices nestedWeight retentionExpectation
  simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def,
    ← Multiset.sum_map_mul_left, mul_assoc]

/-- Joint probabilities normalize to one. -/
theorem sum_nestedWeight (I : Multiset C) (a : ℝ) :
    ((nestedChoices I).map (nestedWeight I a)).sum = 1 := by
  have h := nestedExpectation_eq I a (fun _ _ => 1)
  simp only [mul_one, averagedRetentionWeight_sum _ one_pos, retentionExpectation_const] at h
  exact h

end

end

end Papers.arxiv_2609_32357
