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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Solar strength, angular scale and pulse weights for the circular model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `amplitude` is given by `(solar 0 0).strength`. -/
def amplitude := (solar 0 0).strength
/-- `base` is given by `unitAction * 10^70 * amplitude`. -/
def base := unitAction * 10^70 * amplitude
/-- `swing` is given by `rate*100000`. -/
def swing := rate*100000
/-- `leading` is given by `base * (60000000 * rate)`. -/
def leading := base * (60000000 * rate)

theorem solar_frequency : 19909867014/10^17 ≤ rate ∧ rate ≤ 19909867016/10^17 := by
  rw [rate,Real.le_sqrt (by norm_num) (by norm_num [solarGM,emGM,au]),Real.sqrt_le_iff]
  norm_num [solarGM,emGM,au]

theorem amplitude_limits :
    2777324470/10^53 ≤ amplitude ∧ amplitude ≤ 2777324471/10^53 := by
  have he : rate^4 = ((solarGM+emGM)/au^3)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,rate,Real.sq_sqrt (by norm_num [solarGM,emGM,au])]
  have hx : amplitude = 4*coupling*au^2*rate^4 := rfl
  rw [hx,he]
  norm_num [coupling,solarGM,emGM,au,distance,light]

theorem base_range : 436308963/10^43 ≤ base ∧ base ≤ 436308965/10^43 := by
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right unit_bounds.1.le
    (by norm_num : (0:ℝ) ≤ 10^70)) amplitude_limits.1
    (by norm_num) (mul_nonneg unit_pos.le (by norm_num))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right unit_bounds.2.le
    (by norm_num : (0:ℝ) ≤ 10^70)) amplitude_limits.2
    (le_trans (by norm_num) amplitude_limits.1) (by norm_num)
  unfold base
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

theorem base_positive : 0 < base := lt_of_lt_of_le (by norm_num) base_range.1

theorem swing_range : 0 ≤ swing ∧ swing ≤ 199099/10^7 := by
  unfold swing
  exact ⟨by linarith only [solar_frequency.1],by linarith only [solar_frequency.2]⟩

theorem leading_range : 52121120/10^41 ≤ leading ∧ leading ≤ 52121122/10^41 := by
  have h1 := mul_le_mul base_range.1 solar_frequency.1 (by norm_num) base_positive.le
  have h2 := mul_le_mul base_range.2 solar_frequency.2
    (le_trans (by norm_num) solar_frequency.1) (by norm_num)
  unfold leading
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
