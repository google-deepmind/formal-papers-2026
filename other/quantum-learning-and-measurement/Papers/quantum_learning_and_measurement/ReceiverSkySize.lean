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

public import Papers.quantum_learning_and_measurement.ReceiverSkyMetric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A certified information interval per independent tagged exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

lemma factor_bounds :
    400012/10^73 ≤ 4*oddMoment^2*fraction*major^2 ∧
    4*oddMoment^2*fraction*major^2 ≤ 400050/10^73 ∧
    400012/10^73 ≤ 4*oddMoment^2*(1-fraction)*minor^2 ∧
    4*oddMoment^2*(1-fraction)*minor^2 ≤ 400050/10^73 := by
  have hj := action_positive
  obtain ⟨ha,hb⟩ := axis_positive
  obtain ⟨l,u⟩ := sine_range
  obtain ⟨a,b,c,d⟩ := axis_limits
  have h0 := fraction_bounds.1
  have h1 := sub_nonneg.mpr fraction_bounds.2
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ 4*(5211939/10^40)^2*fraction*(10095484/10^7)^2 := by norm_num [fraction]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 4*(5212113/10^40)^2*fraction*(10095487/10^7)^2 := by gcongr
      _ ≤ _ := by norm_num [fraction]
  · calc
      _ ≤ 4*(5211939/10^40)^2*(1-fraction)*(1954324/10^7)^2 := by norm_num [fraction]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 4*(5212113/10^40)^2*(1-fraction)*(1954338/10^7)^2 := by gcongr
      _ ≤ _ := by norm_num [fraction]

theorem phase_enclosure (φ : ℝ) :
    400012/10^73 ≤ phaseInfo φ ∧ phaseInfo φ ≤ 400050/10^73 := by
  obtain ⟨a,b,c,d⟩ := factor_bounds
  have bound (v : ℝ) : v*Real.cos φ^2 + v*Real.sin φ^2 = v := by
    rw [← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have h : phaseInfo φ = (4*oddMoment^2*fraction*major^2)*Real.cos φ^2 +
      (4*oddMoment^2*(1-fraction)*minor^2)*Real.sin φ^2 := by unfold phaseInfo; ring
  rw [h]
  constructor
  · exact (bound _).symm.trans_le (add_le_add
      (mul_le_mul_of_nonneg_right a (sq_nonneg _)) (mul_le_mul_of_nonneg_right c (sq_nonneg _)))
  exact (add_le_add (mul_le_mul_of_nonneg_right b (sq_nonneg _))
    (mul_le_mul_of_nonneg_right d (sq_nonneg _))).trans_eq (bound _)

theorem positive_info (φ : ℝ) : 0 < phaseInfo φ :=
  lt_of_lt_of_le (by norm_num) (phase_enclosure φ).1

theorem retained (φ I : ℝ) (h : Rate (fun x y => roots (observed x) (observed y)) φ I) :
    100*I / phaseInfo φ = 100 := by
  rw [tendsto_nhds_unique h (record_rate φ),mul_div_cancel_right₀ _ (positive_info _).ne']

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
