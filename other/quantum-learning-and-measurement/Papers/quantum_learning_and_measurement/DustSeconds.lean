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

public import Papers.quantum_learning_and_measurement.DustLedger

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact energy with physical units and a narrow interval for focusing
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


theorem panel_impulse (t : ℝ) :
    impulse earth t = (tick/10^70) • impulse (wave template) (t/tick) := by
  have ht : tick ≠ 0 := by norm_num [tick]
  rw [impulse]
  unfold earth
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_div (wave template) ht,
    zero_div,smul_smul,impulse]
  congr 1
  ring

theorem physical_energy :
    energy earth finish = (tick^2/10^70)^2 * ((energyInteger:ℝ)/(36*840)) := by
  let g := fun t : ℝ => (200-t)*‖impulse (wave template) t‖^2
  have ht : tick ≠ 0 := by norm_num [tick]
  have hu : finish/tick = 200 := by norm_num [finish,tick]
  have hf : (fun s => (finish-s)*‖impulse earth s‖^2) =
      fun s => tick * (tick/10^70)^2 * g (s/tick) := by
    funext s
    dsimp only [g]
    rw [panel_impulse,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    norm_num [finish,tick]
    ring
  rw [← raw_energy,energy,hf,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div g ht,zero_div,hu,smul_eq_mul]
  change _ * (tick * energy (wave template) 200) = _
  ring

/-- `minEffect` is given by `307093426926778584899695912 / 10^95`. -/
def minEffect : ℝ := 307093426926778584899695912 / 10^95
/-- `maxEffect` is given by `307093426926778584899695913 / 10^95`. -/
def maxEffect : ℝ := 307093426926778584899695913 / 10^95

theorem area_positive : 0 < detPlane := by
  have h := (abs_le.mp focusing_error).1
  rw [physical_energy] at h
  norm_num [tick,energyInteger] at h
  linarith only [h]

theorem area_difference : minEffect < 1/(4*detPlane) - 1/4 ∧
    1/(4*detPlane) - 1/4 < maxEffect := by
  have h := abs_le.mp focusing_error
  rw [physical_energy] at h
  have hp : 0 < 4*detPlane := mul_pos (by norm_num) area_positive
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hp,sub_lt_iff_lt_add,div_lt_iff₀ hp]
  unfold minEffect maxEffect
  norm_num [tick,energyInteger] at h
  constructor <;> linarith only [h.1,h.2]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
