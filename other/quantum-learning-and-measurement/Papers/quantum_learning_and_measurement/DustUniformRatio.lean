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

public import Papers.quantum_learning_and_measurement.DustUniformEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit cubic remainder for the net probability of a contact
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

theorem near : |1-p.detJ| ≤ 3*p.ξ^2 := by
  have ha := abs_le.mp p.det_error
  have hc := mul_le_mul_of_nonneg_left p.quarter (sq_nonneg p.ξ)
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hc,p.energy_nonneg,p.energy_upper,sq_nonneg p.ξ]

theorem lower : 13/16 ≤ p.detJ := by
  linarith only [(abs_le.mp p.near).2,pow_le_pow_left₀ p.nonneg p.quarter 2]

theorem positive : 0 < p.detJ := lt_of_lt_of_le (by norm_num) p.lower

theorem net_error :
    |1/(4*p.detJ) - 1/4 - energy p.E p.T/2| ≤ 4*p.ξ^3 := by
  have np := p.nonneg
  have hp := p.positive
  have hn := p.energy_nonneg
  have he : 1/(4*p.detJ) - 1/4 - energy p.E p.T/2 =
      (-(p.detJ-(1-2*energy p.E p.T)) + 2*energy p.E p.T*(1-p.detJ))/(4*p.detJ) := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < 4*p.detJ by positivity),div_le_iff₀ (by positivity)]
  have hm : |2*energy p.E p.T*(1-p.detJ)| ≤ 2*(p.ξ^2/12)*(3*p.ξ^2) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*energy p.E p.T by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left p.energy_upper (by norm_num)) p.near
      (abs_nonneg _) (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  have hc := mul_le_mul_of_nonneg_left p.quarter (show 0 ≤ p.ξ^3 by positivity)
  have hl := mul_le_mul_of_nonneg_left p.lower (show 0 ≤ p.ξ^3 by positivity)
  linarith only [p.det_error,hm,hc,hl,show 0 ≤ p.ξ^3 by positivity]

end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
