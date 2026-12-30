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

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinPort

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The measured sum of Pauli Y signs for independent noisy outputs -/

open Matrix Phase QuantumLearning.GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `reading` is given by `∑ i, sign (y i)`. -/
def reading (y : ι → Bool) : ℝ := ∑ i, sign (y i)

/-- `weight` is given by `∏ i, p i (y i)`. -/
def weight (p : ι → Bool → ℝ) (y : ι → Bool) : ℝ := ∏ i, p i (y i)

/-- `law` is given by `fun i => kernel v (x i)`. -/
def law (v : ℝ) (x : ι → Bool) : ι → Bool → ℝ := fun i => kernel v (x i)

/-- `perturb` is given by `if j = i then sign b * v / 2 else kernel v (x j) b`. -/
def perturb (v : ℝ) (x : ι → Bool) (i j : ι) (b : Bool) : ℝ :=
  if j = i then sign b * v / 2 else kernel v (x j) b

theorem unit_sign (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem kernel_moments (v : ℝ) (x : Bool) :
    (∑ b, kernel v x b) = 1 ∧ (∑ b, sign b * kernel v x b) = v * sign x := by
  cases x <;> simp [kernel,sign] <;> constructor <;> ring

theorem total_weight (p : ι → Bool → ℝ) :
    ∑ y, weight p y = ∏ i, ∑ b, p i b :=
  (Fintype.prod_sum (κ := fun _ : ι => Bool) p).symm

/-- `marked` is given by `if j = i then sign b * p j b else p j b`. -/
def marked (p : ι → Bool → ℝ) (i j : ι) (b : Bool) :=
  if j = i then sign b * p j b else p j b

theorem weight_marked (p : ι → Bool → ℝ) (i : ι) (y : ι → Bool) :
    weight (marked p i) y = sign (y i) * weight p y := by
  rw [weight,weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => p j (y j)) (Finset.mem_univ i),
    marked,ite_eq_left rfl,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)

theorem one_site (p : ι → Bool → ℝ) (i : ι) :
    ∑ y, sign (y i) * weight p y =
      (∑ b, sign b * p i b) * ∏ j ∈ Finset.univ.erase i, ∑ b, p j b := by
  simp only [← weight_marked,total_weight]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp only [marked,ite_true]
  · exact Finset.prod_congr rfl fun j hj => Finset.sum_congr rfl fun b _ =>
      ite_eq_right (Finset.ne_of_mem_erase hj)

theorem perturb_mean (v : ℝ) (x : ι → Bool) (i : ι) :
    ∑ y, reading y * weight (perturb v x i) y = v := by
  simp only [reading,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · rw [one_site]
    have h : (∏ j ∈ Finset.univ.erase i, ∑ b, perturb v x i j b) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [perturb,ite_eq_right (Finset.ne_of_mem_erase hj),(kernel_moments _ _).1]
    rw [h,mul_one]
    simp [perturb,sign]
    ring
  · intro j _ hji
    rw [one_site]
    have hz : ∑ b, perturb v x i i b = 0 := by simp [perturb,sign]; ring
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ _⟩) hz,mul_zero]
  · simp

theorem correlation (v : ℝ) (x : ι → Bool) (i j : ι) :
    ∑ y, sign (y i) * sign (y j) * weight (law v x) y =
      v^2 * (sign (x i) * sign (x j)) + if i = j then 1-v^2 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [unit_sign,one_mul,mul_one,ite_true,total_weight,law,
      (kernel_moments _ _).1,Finset.prod_const_one]
    ring
  simp only [mul_assoc,← weight_marked (law v x) j]
  rw [one_site,ite_eq_right h,add_zero]
  have ht : (∏ k ∈ Finset.univ.erase i, ∑ b, marked (law v x) j k b) = v * sign (x j) := by
    rw [Finset.prod_eq_single j]
    · simp only [marked,law,ite_true,(kernel_moments _ _).2]
    · intro k _ hkj
      simp only [marked,law,ite_eq_right hkj,(kernel_moments _ _).1]
    · exact fun hj => False.elim (hj (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩))
  rw [ht]
  simp only [marked,ite_eq_right h,law,(kernel_moments _ _).2]
  ring

theorem output_second (v : ℝ) (x : ι → Bool) :
    ∑ y, (reading y)^2 * weight (law v x) y =
      v^2 * (reading x)^2 + Fintype.card ι * (1-v^2) := by
  have hr (y : ι → Bool) : (reading y)^2 = ∑ i, ∑ j, sign (y i) * sign (y j) := by
    rw [reading,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hr,Finset.sum_mul]
  rw [Finset.sum_comm]
  have e (i : ι) : (∑ y, ∑ j, sign (y i) * sign (y j) * weight (law v x) y) =
      ∑ j, (v^2 * (sign (x i) * sign (x j)) + if i = j then 1-v^2 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => correlation v x i j
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
