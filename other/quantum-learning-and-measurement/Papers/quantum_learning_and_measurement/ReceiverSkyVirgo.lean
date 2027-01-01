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

public import Papers.quantum_learning_and_measurement.ReceiverSkyPointTide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A projected tide for a specified Virgo point approximation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- These are adopted central values, conditional inputs to the model. -/
def virgoMass : ℝ := 63 * 10^13
/-- `virgoDistance` is given by `16.5 * metreMpc`. -/
def virgoDistance : ℝ := 16.5 * metreMpc
/-- `virgo` is given by `source virgoMass virgoDistance 1`. -/
def virgo : ℂ := source virgoMass virgoDistance 1

theorem parsec_interval : 30856775814913672 < metrePC ∧ metrePC < 30856775814913674 := by
  unfold metrePC metreAU
  rw [lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem virgo_distance : 5091368009460755*10^8 < virgoDistance ∧
    virgoDistance < 5091368009460757*10^8 := by
  unfold virgoDistance metreMpc
  constructor <;> linarith only [parsec_interval.1,parsec_interval.2]

theorem virgo_strength :
    9502545862990 / 10^49 < ‖virgo‖ ∧ ‖virgo‖ < 9502545862991 / 10^49 := by
  have hd : 0 < virgoDistance := lt_trans (by norm_num) virgo_distance.1
  have hl := pow_lt_pow_left₀ virgo_distance.1 (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have hu := pow_lt_pow_left₀ virgo_distance.2 hd.le (by decide : (3:ℕ) ≠ 0)
  rw [virgo,source_norm (by norm_num [virgoMass]) hd,norm_one,one_pow,mul_one,
    favorable,strength,← mul_div_assoc,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  unfold gmSun virgoMass
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

theorem virgo_size :
    9502545862990 / 10^39 < (100000:ℝ)^2*‖virgo‖ ∧
    (100000:ℝ)^2*‖virgo‖ < 9502545862991 / 10^39 := by
  constructor <;> linarith only [virgo_strength.1,virgo_strength.2]

theorem virgo_small : (100000:ℝ)^2*‖virgo‖ ≤ 1/1000 :=
  virgo_size.2.le.trans (by norm_num)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
