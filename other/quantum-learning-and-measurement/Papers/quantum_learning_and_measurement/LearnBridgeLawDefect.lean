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

public import Papers.quantum_learning_and_measurement.LearnBridgeSampleBlocks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Hellinger distances and the directed square-root defect under extension of a record
-/

open Finset
open scoped Real
noncomputable section
namespace QuantumLearning.ProductTest.Law

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  {a b t u v : ℝ} (P Q : Law X)

/-- `wedge` is given by `(max (√a - √b) 0)^2`. -/
def wedge (a b : ℝ) := (max (√a - √b) 0)^2

/-- `defect` is given by `∑ i, wedge (P.p i) (Q.p i)`. -/
def defect := ∑ i, wedge (P.p i) (Q.p i)

/-- `distance` is given by `∑ i, (√(P.p i) - √(Q.p i))^2`. -/
def distance := ∑ i, (√(P.p i) - √(Q.p i))^2

theorem distance_pos : 0 ≤ P.distance Q := sum_nonneg fun _ _ => sq_nonneg _

theorem distance_symm : P.distance Q = Q.distance P :=
  sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem wedge_le (a b : ℝ) : wedge a b ≤ (√a - √b)^2 := by
  unfold wedge
  rcases le_total (√a - √b) 0 with h | h
  · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_left h]

theorem wedge_mono (h : b ≤ t) (a : ℝ) : wedge a t ≤ wedge a b :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max
    (sub_le_sub_left (Real.sqrt_le_sqrt h) _) le_rfl) 2

theorem wedge_eq (h : b ≤ a) : wedge a b = (√a - √b)^2 := by
  rw [wedge,max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

theorem wedge_self (a : ℝ) : wedge a a = 0 := by simp [wedge]

theorem defect_le : P.defect Q ≤ P.distance Q :=
  sum_le_sum fun _ _ => wedge_le _ _

theorem distance_expansion (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i, (√(a * P.p i) - √(b * Q.p i))^2 =
      (√a - √b)^2 + √a * √b * P.distance Q := by
  have h (i) : (√(a * P.p i) - √(b * Q.p i))^2 =
      (a - √a * √b) * P.p i + (b - √a * √b) * Q.p i +
      √a * √b * (√(P.p i) - √(Q.p i))^2 := by
    rw [Real.sqrt_mul ha,Real.sqrt_mul hb,sub_sq,mul_pow,mul_pow,sub_sq,
      Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt (P.pos i),Real.sq_sqrt (Q.pos i)]
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,P.total,Q.total,
    sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb,distance]
  ring

theorem join (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i, wedge (a * P.p i) (b * Q.p i) ≤ wedge a b + a * P.distance Q := by
  have h (v : ℝ) (hv : 0 ≤ v) :
      ∑ i, wedge (a * P.p i) (v * Q.p i) ≤
        (√a - √v)^2 + √a * √v * P.distance Q :=
    (sum_le_sum fun _ _ => wedge_le _ _).trans_eq (P.distance_expansion Q ha hv)
  rcases le_total b a with he | he
  · rw [wedge_eq he]
    refine (h _ hb).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (P.distance_pos Q)))
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)).trans_eq
      ((sq _).symm.trans (Real.sq_sqrt ha))
  refine (sum_le_sum fun i _ => wedge_mono (mul_le_mul_of_nonneg_right he (Q.pos i)) _).trans
    ((h _ ha).trans ?_)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,← sq,Real.sq_sqrt ha]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem wedge_gain (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (a-b)*t ≤ 2*√a * max (√a-√b) 0 := by
  rcases le_total b a with h | h
  · rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    refine (mul_le_of_le_one_right (sub_nonneg.mpr h) ht.2).trans ?_
    nlinarith [sq_nonneg (√a - √b),Real.sq_sqrt ha,Real.sq_sqrt hb]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.1).trans
    (mul_nonneg (by positivity) (le_max_right _ _))

theorem advantage {f : X → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    P.avg f - Q.avg f ≤ 2 * √(P.defect Q) := by
  rw [avg,avg,← sum_sub_distrib]
  simp only [← sub_mul]
  refine (sum_le_sum fun i _ => wedge_gain (P.pos i) (Q.pos i) (hf i)).trans ?_
  simp only [mul_assoc,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => √(P.p i)) (fun i => max (√(P.p i)-√(Q.p i)) 0)).trans_eq ?_
  simp only [Real.sq_sqrt (P.pos _),P.total,Real.sqrt_one,one_mul]
  rfl


end QuantumLearning.ProductTest.Law
end

end Papers.quantum_learning_and_measurement
