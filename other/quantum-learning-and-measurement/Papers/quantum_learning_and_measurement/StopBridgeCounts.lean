/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Concentration for counts of unrestricted attempts

All probabilities here are explicit sums on finite outcome words.
No lower bound on a positive outcome mass is assumed.
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


/-- Abbreviation for `Fin n → Fin k`. -/
abbrev Word (n k : ℕ) := Fin n → Fin k

variable {n k : ℕ}

/-- `count` is given by `(univ.filter (fun i => ω i = j)).card`. -/
def count (ω : Word n k) (j : Fin k) := (univ.filter (fun i => ω i = j)).card
/-- `weight` is given by `∏ i, r (ω i)`. -/
def weight (r : Fin k → ℝ) (ω : Word n k) := ∏ i, r (ω i)

open Classical in
/-- `chance` is given by `∑ ω, if A ω then weight r ω else 0`. -/
def chance (r : Fin k → ℝ) (A : Word n k → Prop) :=
  ∑ ω, if A ω then weight r ω else 0

/-- Fields of `Mass` for concentration for counts of unrestricted attempts: `positive`, `total`.
-/
structure Mass (r : Fin k → ℝ) : Prop where
  /-- `Mass.positive` has type `∀ j, 0 ≤ r j`. -/
  positive : ∀ j, 0 ≤ r j
  /-- `Mass.total` has type `∑ j, r j = 1`. -/
  total : ∑ j, r j = 1

theorem Schedule.mass (s : Schedule) : Mass (fun j : Fin s.R => s.q j) :=
  ⟨fun j => s.law.nonneg _ j.isLt,(sum_range s.q).symm.trans s.law.mass⟩

namespace Mass
variable {r : Fin k → ℝ} (h : Mass r)

include h

theorem weight_nonnegative (ω : Word n k) : 0 ≤ weight r ω :=
  prod_nonneg fun _ _ => h.positive _

theorem normalized (n : ℕ) : ∑ ω : Word n k, weight r ω = 1 := by
  rw [show (∑ ω : Word n k, weight r ω) =
      ∏ _ : Fin n, ∑ j : Fin k, r j from
    (Fintype.prod_sum (fun (_ : Fin n) (j : Fin k) => r j)).symm]
  simp only [h.total,prod_const_one]

theorem chance_nonnegative (A : Word n k → Prop) : 0 ≤ chance r A := by
  classical
  exact sum_nonneg fun ω _ => ite_nonneg (h.weight_nonnegative ω) le_rfl

theorem chance_mono {A B : Word n k → Prop} (hab : ∀ ω, A ω → B ω) :
    chance r A ≤ chance r B := by
  classical
  refine sum_le_sum fun ω _ => ?_
  by_cases ha : A ω
  · rw [ite_eq_left ha,ite_eq_left (hab ω ha)]
  · rw [ite_eq_right ha]
    exact ite_nonneg (h.weight_nonnegative ω) le_rfl

theorem complement (A : Word n k → Prop) : chance r A + chance r (fun ω => ¬ A ω) = 1 := by
  classical
  rw [chance,chance,← sum_add_distrib]
  refine (sum_congr rfl fun ω _ => ?_).trans (h.normalized n)
  by_cases ha : A ω <;> simp [ha]

theorem union_bound {ι : Type} [Fintype ι] (A : ι → Word n k → Prop) :
    chance r (fun ω => ∃ i, A i ω) ≤ ∑ i, chance r (A i) := by
  classical
  unfold chance
  rw [sum_comm (s := univ) (t := univ) (f := fun i ω => if A i ω then weight r ω else 0)]
  refine sum_le_sum fun ω _ => ?_
  have hp (i) (_ : i ∈ univ) : 0 ≤ if A i ω then weight r ω else 0 :=
    ite_nonneg (h.weight_nonnegative ω) le_rfl
  by_cases he : ∃ i, A i ω
  · rw [ite_eq_left he]
    obtain ⟨i,hi⟩ := he
    exact (ite_eq_left (e := (0 : ℝ)) (t := weight r ω) hi).symm.trans_le
      (single_le_sum hp (mem_univ i))
  · rw [ite_eq_right he]
    exact sum_nonneg hp

theorem mgf (n : ℕ) (j : Fin k) (t : ℝ) :
    (∑ ω : Word n k, weight r ω * Real.exp (t * count ω j)) =
      (1 + r j * (Real.exp t - 1))^n := by
  classical
  let f (i : Fin k) := r i * Real.exp (t * (if i = j then 1 else 0))
  have hf : ∑ i, f i = 1 + r j * (Real.exp t - 1) := by
    have he (i : Fin k) : f i = r i + if i = j then r j * (Real.exp t - 1) else 0 := by
      by_cases h' : i = j
      · subst i
        simp [f]
        ring
      · simp [f,h']
    simp only [he,sum_add_distrib,h.total,sum_ite_eq', mem_univ,ite_true]
  have hw (ω : Word n k) :
      weight r ω * Real.exp (t * count ω j) = ∏ i, f (ω i) := by
    unfold f weight count
    rw [← sum_boole,Finset.mul_sum,Real.exp_sum,prod_mul_distrib]
  simp only [hw]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin k) => f i)]
  simp [hf]

theorem count_tail (j : Fin k) (t a : ℝ) (A : Word n k → Prop)
    (ha : ∀ ω, A ω → a ≤ t * count ω j) :
    chance r A ≤ Real.exp ((n : ℝ) * (r j * (Real.exp t - 1)) - a) := by
  classical
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _), chance,Finset.sum_mul]
  calc
    _ ≤ ∑ ω : Word n k, weight r ω * Real.exp (t * count ω j) := by
      refine sum_le_sum fun ω _ => ?_
      by_cases hw : A ω
      · rw [ite_eq_left hw]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ha ω hw)) (h.weight_nonnegative ω)
      · rw [ite_eq_right hw,zero_mul]
        exact mul_nonneg (h.weight_nonnegative ω) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [h.mgf,Real.exp_natCast_mul]
      have hr := (single_le_sum (f := r) (fun j _ => h.positive j) (mem_univ j)).trans_eq h.total
      refine pow_le_pow_left₀ ?_ ?_ n
      · nlinarith only [hr,mul_nonneg (h.positive j) (Real.exp_pos t).le]
      · rw [add_comm]
        exact Real.add_one_le_exp _

end Mass
end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
