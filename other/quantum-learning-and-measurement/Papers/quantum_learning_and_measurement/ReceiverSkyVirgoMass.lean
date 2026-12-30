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

public import Papers.quantum_learning_and_measurement.ReceiverSkyVirgo

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Kilograms switched into capture and the residual after losses for the same tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `virgoRun` in kilograms switched into capture and the residual after losses for the same tide.
-/
def virgoRun := staticRun virgo (T := 100000) (by norm_num) (virgo_small.trans (by norm_num))

theorem virgo_capture {r : ℝ} (hr : 0 < r) :
    6014.63 < solarKg * causedShare virgoRun r ∧
    solarKg * causedShare virgoRun r < 6014.64 ∧
    299259/10^28 < solarKg * netShare virgoRun r ∧
    solarKg * netShare virgoRun r < 299260/10^28 := by
  let x := (100000:ℝ)^2*‖virgo‖
  have hp : 0 ≤ x := by unfold x; positivity
  have hl : 9502545862990/10^39 < x := virgo_size.1
  have hu : x < 9502545862991/10^39 := virgo_size.2
  have hx₁ := pow_lt_pow_left₀ hl (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hx₂ := pow_lt_pow_left₀ hu hp (by decide : (2:ℕ) ≠ 0)
  have hx₃ := pow_lt_pow_left₀ hu hp (by decide : (3:ℕ) ≠ 0)
  have ha : 3024754292104/10^39 < x/π :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith only [hl,Real.pi_lt_d20])
  have hb : x/π < 3024754292106/10^39 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith only [hu,Real.pi_gt_d20])
  obtain ⟨_,hg,hn⟩ := static_fractions virgo (by norm_num) virgo_small hr
  change |causedShare virgoRun r - x/π| ≤ 15*x^2 at hg
  change |netShare virgoRun r - x^2/6| ≤ 17*x^3 at hn
  obtain ⟨a,b⟩ := abs_le.mp hg
  obtain ⟨c,d⟩ := abs_le.mp hn
  unfold solarKg
  exact ⟨by linarith only [a,hx₂,ha],by linarith only [b,hx₂,hb],
         by linarith only [c,hx₁,hx₃],by linarith only [d,hx₂,hx₃]⟩

theorem virgo_detection :
    895692/10^30 < calibrated 0 virgo - 1/2 ∧
    calibrated 0 virgo - 1/2 < 895693/10^30 ∧
    ∀ p, achievable 0 virgo constantSky p ↔ p ≤ 1/2 := by
  have ha := mul_lt_mul_of_pos_left virgo_strength.1 response_positive
  have hb := mul_lt_mul_of_pos_left virgo_strength.2 response_positive
  let d := response * ‖virgo‖
  have hl : 17913841826/10^34 < d := by unfold d; linarith only [ha,response_bounds.1]
  have hu : d < 17913841827/10^34 := by unfold d; linarith only [hb,response_bounds.2]
  have hd := pow_lt_pow_left₀ hu (lt_trans (by norm_num) hl).le (by decide : (3:ℕ) ≠ 0)
  have hs : response * ‖virgo-(0:ℂ)‖ ≤ π/2 := by
    rw [sub_zero]
    exact le_trans hu.le (by linarith only [Real.pi_gt_three])
  have hx := advantage_estimate 0 virgo hs
  rw [sub_zero] at hx
  change d/2 - d^3/4 ≤ calibrated 0 virgo - 1/2 ∧ calibrated 0 virgo - 1/2 ≤ d/2 at hx
  exact ⟨by linarith only [hl,hx.1,hd],by linarith only [hu,hx.2],
    fun p => (catalog_odds _ _ p).2⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
