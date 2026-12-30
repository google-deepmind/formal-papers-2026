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

public import Papers.quantum_learning_and_measurement.ReceiverPrice
public import Papers.quantum_learning_and_measurement.ReceiverMeasurement
public import Papers.quantum_learning_and_measurement.ReceiverSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A protected experiment versus arbitrary finite compulsory sign schedules
-/

noncomputable section
namespace QuantumLearning.Receiver

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


/-- A fixed two-point estimate with local unit signal slope and both
nuisance slopes zero. Its locked variance is the stated second moment. -/
def Calibrated (P : Direction → Bool → ℝ → ℝ) (a s : ℝ) : Prop :=
  (∀ d t, (∀ y, 0 ≤ P d y t) ∧ ∑ y, P d y t = 1) ∧
  (∀ d, ∑ y, outcome y / a * P d y 0 = 0) ∧
  (∀ d, ∑ y, (outcome y / a)^2 * P d y 0 = s) ∧
  Selective (fun d t => ∑ y, outcome y / a * P d y t) 1

theorem sign_calibration {P : Direction → Bool → ℝ → ℝ} {a : ℝ}
    (hp : ∀ d t, (∀ y, 0 ≤ P d y t) ∧ ∑ y, P d y t = 1) (ha : 0 < a)
    (h : ∀ d y, P d y 0 = 1 / 2 ∧ HasDerivAt (P d y) (outcome y * (a * d.signal) / 2) 0) :
    Calibrated P a (1 / a^2) := by
  refine ⟨hp,fun d => ?_,fun d => ?_,fun d => ?_⟩
  · rw [Fintype.sum_bool,(h d true).1,(h d false).1]
    norm_num [outcome]
    ring
  · rw [Fintype.sum_bool,(h d true).1,(h d false).1]
    norm_num [outcome]
    ring
  · have hx := (((h d true).2.const_mul (outcome true / a)).add
      ((h d false).2.const_mul (outcome false / a)))
    have he : outcome true / a * (outcome true * (a*d.signal) / 2) +
        outcome false / a * (outcome false * (a*d.signal) / 2) = 1*d.signal := by
      norm_num [outcome]
      field_simp
      ring
    rw [he] at hx
    simp only [Fintype.sum_bool]
    exact hx

theorem device_calibrated :
    ∃ Z : Step → Mat Wire, (∀ i, cross channelSpace (Z i)) ∧
      Calibrated (fun d y => finalLaw exposureLoss (speeds d) Z (signPOVM y)) gain (1/gain^2) := by
  obtain ⟨Z,hZ,h⟩ := one_device exposureLoss_valid strength_valid
  refine ⟨Z,hZ, sign_calibration (fun d t => sign_prob exposureLoss_valid hZ (speeds d) t)
    gain_pos (fun d y => ?_)⟩
  rw [← protected_response]
  exact h (speeds d) y

theorem comparison_unit {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Report template f s) (hs : Selective f 1) :
    (26:ℝ)/25 * (1/gain^2) < s - (f (residual location) 0)^2 := by
  have hu := template_upper h hs
  rw [one_pow] at hu
  have hv : 0 < s - (f (residual location) 0)^2 := by
    by_contra! he
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg he (Nat.cast_nonneg _)))
        (zero_lt_one.trans_le hu)
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (pow_pos gain_pos 2)]
  calc
    _ ≤ (26:ℝ)/25 * ((s - (f (residual location) 0)^2) * upper) := by
      simpa using mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 26/25 by norm_num)
    _ = (s - (f (residual location) 0)^2) * (26/25 * upper) := by ring
    _ < _ := mul_lt_mul_of_pos_left gain_bound hv

theorem strict_advantage :
    ∃ (Z : Step → Mat Wire) (a v : ℝ), (∀ i, cross channelSpace (Z i)) ∧
      (∀ y, (signPOVM y).PosSemidef) ∧ (∑ y, signPOVM y) = 1 ∧ 0 < v ∧
      Calibrated (fun d y => finalLaw exposureLoss (speeds d) Z (signPOVM y)) a v ∧
      ∀ f s, Report template f s → Selective f 1 →
        26/25 * v < s - (f (residual location) 0)^2 := by
  obtain ⟨Z,hZ,h⟩ := device_calibrated
  exact ⟨Z,gain,1/gain^2,hZ,sign_pos,sign_sum,one_div_pos.mpr (pow_pos gain_pos 2),
    h,fun _ _ => comparison_unit⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
