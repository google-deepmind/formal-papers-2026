/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Parity
public import Papers.arxiv_2609_32357.Sensitivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.NormNum

/-! # Averaging over neighboring messages

The last step of the parity lower-bound argument in Section 4.3.2 of arXiv:2609.32357v1
converts distances between laws for neighboring messages to average sensitivity on a
satisfiable instance. The two messages share the instance obtained by deleting their
respective constraint fixing the flipped bit.
-/

namespace Papers.arxiv_2609_32357

public section

open scoped BigOperators

namespace SystematicParityTests

variable {n k m : ℕ}

private def flip (i : Fin k) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  right_inv σ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]

/-- Flipping the comparison bit in every message preserves the sum over directed edges. -/
theorem sum_message_flip {G : Type*} [AddCommMonoid G] (f : (Fin k → Bool) → Fin k → G) :
    (∑ σ : Fin k → Bool, ∑ i : Fin k, f (Function.update σ i (!σ i)) i) =
      ∑ σ : Fin k → Bool, ∑ i : Fin k, f σ i := by
  calc
    _ = ∑ i : Fin k, ∑ σ : Fin k → Bool, f (flip i σ) i := Finset.sum_comm
    _ = ∑ i : Fin k, ∑ σ : Fin k → Bool, f σ i := by
      apply Finset.sum_congr rfl
      intro i _
      exact Fintype.sum_equiv (flip i) (fun σ => f (flip i σ) i) (fun σ => f σ i)
        (fun _ => rfl)
    _ = _ := Finset.sum_comm
private theorem sum_message_deletion_cost_le (C : SystematicParityTests n k m) (A : Algorithm)
    (σ : Fin k → Bool) (hk : 0 < k) :
    (∑ i : Fin k, wasserstein (A (C.parityInstance σ))
      (A ((C.parityInstance σ).erase (C.messageConstraint σ i)))) ≤
      (2 * (m : ℝ) + k) * averageSensitivity A (C.parityInstance σ) := by
  let I := C.parityInstance σ
  let f := fun c => wasserstein (A I) (A (I.erase c))
  have hcard : I.card = 2 * m + k := (C.parityInstance_sizes σ).2
  have hpos : 0 < I.card := by rw [hcard]; omega
  rw [averageSensitivity_eq_div A I (Multiset.card_pos.mp hpos)]
  have hreal : (I.card : ℝ) = 2 * (m : ℝ) + k := by exact_mod_cast hcard
  rw [← hreal, mul_div_cancel₀ _ (by exact_mod_cast hpos.ne')]
  change (∑ i : Fin k, f (C.messageConstraint σ i)) ≤ (I.map f).sum
  have hI : I.map f =
      ((Finset.univ : Finset (Fin m)).val.map C.firstTest).map f +
      ((Finset.univ : Finset (Fin m)).val.map C.secondTest).map f +
      ((Finset.univ : Finset (Fin k)).val.map (C.messageConstraint σ)).map f := by
    simp only [I, parityInstance, Multiset.map_add]
  rw [hI, Multiset.sum_add]
  have hnonneg (s : Multiset (Constraint (Variable n m))) : 0 ≤ (s.map f).sum := by
    apply Multiset.sum_nonneg
    intro a ha
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
    exact wasserstein_nonneg _ _
  have hmsg : (∑ i : Fin k, f (C.messageConstraint σ i)) =
      (((Finset.univ : Finset (Fin k)).val.map (C.messageConstraint σ)).map f).sum := by
    rw [Multiset.map_map]
    rfl
  rw [Multiset.sum_add, hmsg]
  exact le_add_of_nonneg_left (add_nonneg (hnonneg _) (hnonneg _))

/-- The sum of outward edge distances in the message cube is bounded by twice the sum of
sensitivity costs of the message instances. -/
theorem sum_neighbor_wasserstein_le (C : SystematicParityTests n k m) (A : Algorithm)
    (hk : 0 < k) :
    (∑ σ : Fin k → Bool, ∑ i : Fin k, wasserstein (A (C.parityInstance σ))
      (A (C.parityInstance (Function.update σ i (!σ i))))) ≤
      2 * (2 * (m : ℝ) + k) *
        ∑ σ : Fin k → Bool, averageSensitivity A (C.parityInstance σ) := by
  let cost := fun (σ : Fin k → Bool) (i : Fin k) =>
    wasserstein (A (C.parityInstance σ))
      (A ((C.parityInstance σ).erase (C.messageConstraint σ i)))
  have htriangle (σ : Fin k → Bool) (i : Fin k) :
      wasserstein (A (C.parityInstance σ)) (A (C.parityInstance (flip i σ))) ≤
        cost σ i + cost (flip i σ) i := by
    unfold cost
    have h := C.parityInstance_erase_flip σ i
    change (C.parityInstance σ).erase (C.messageConstraint σ i) =
      (C.parityInstance (flip i σ)).erase (C.messageConstraint (flip i σ) i) at h
    rw [← h, wasserstein_comm (A (C.parityInstance (flip i σ)))]
    exact wasserstein_triangle _ _ _
  have hsym : (∑ σ : Fin k → Bool, ∑ i : Fin k, cost (flip i σ) i) =
      ∑ σ : Fin k → Bool, ∑ i : Fin k, cost σ i := sum_message_flip cost
  calc
    _ ≤ ∑ σ : Fin k → Bool, ∑ i : Fin k, (cost σ i + cost (flip i σ) i) :=
      Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => htriangle σ i
    _ = 2 * ∑ σ : Fin k → Bool, ∑ i : Fin k, cost σ i := by
      simp only [Finset.sum_add_distrib, hsym, two_mul]
    _ ≤ 2 * ∑ σ : Fin k → Bool,
        (2 * (m : ℝ) + k) * averageSensitivity A (C.parityInstance σ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun σ _ => C.sum_message_deletion_cost_le A σ hk) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end SystematicParityTests

end

end Papers.arxiv_2609_32357
