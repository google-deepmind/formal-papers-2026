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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectFinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact relative entropy price for revealing the live flag
-/

open Finset MeasureTheory Filter
open scoped ENNReal Topology Real NNReal
noncomputable section
namespace QuantumLearning.Stationary
open ProductTest
namespace BinaryDevice
open Info

variable {X : Type} [Fintype X] (B : BinaryDevice) (P Q : Law Bool)

open Calibration InformationTheory Direct

open scoped Classical in
theorem marked_abs : record (B.marked P) ≪ record (B.marked Q) ↔ record P ≪ record Q := by
  rw [ac,ac]
  constructor
  · intro h y hy
    have hi := h (true,y)
    simp only [marked,↓reduceIte,mul_eq_zero,B.contrast.ne',false_or] at hi
    exact hi hy
  · rintro h ⟨a,y⟩
    cases a
    · exact id
    · simpa only [marked,↓reduceIte,mul_eq_zero,B.contrast.ne',false_or] using h y

open scoped Classical in
theorem marked_ratio : divergence (B.marked P) (B.marked Q) = B.κ * divergence P Q := by
  rw [divergence,divergence,Law.avg,Fintype.sum_prod_type,Fintype.sum_bool,Law.avg,mul_sum]
  have hd (x : ℝ) : Real.log (x/x) = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [div_self hx,Real.log_one]
  simp only [ratio,marked,Bool.false_eq_true,↓reduceIte,hd,mul_zero,sum_const_zero,add_zero,
    mul_div_mul_left _ _ B.contrast.ne',mul_assoc]

open scoped Classical in
theorem marked_kl : klDiv (record (B.marked P)) (record (B.marked Q)) =
    ENNReal.ofReal B.κ * klDiv (record P) (record Q) := by
  by_cases h : record P ≪ record Q
  · rw [finite_kl _ _ ((B.marked_abs P Q).mpr h),finite_kl _ _ h,
      marked_ratio,ENNReal.ofReal_mul B.contrast.le]
  · rw [klDiv_of_not_ac (mt (B.marked_abs P Q).mp h),klDiv_of_not_ac h,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr B.contrast).ne']

open scoped Classical in
theorem erase_flag : (record (B.marked P)).map Prod.snd = record (B.noisy P) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
    record_apply _ (measurable_snd (measurableSet_singleton y)),point,hidden,Law.avg,
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Set.indicator,add_comm]

open scoped Classical in
theorem hidden_kl : klDiv (record (B.noisy P)) (record (B.noisy Q)) ≤
    ENNReal.ofReal B.κ * klDiv (record P) (record Q) := by
  rw [← erase_flag, ← erase_flag,← marked_kl]
  exact klDiv_map_le _ _ measurable_snd


end BinaryDevice
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
