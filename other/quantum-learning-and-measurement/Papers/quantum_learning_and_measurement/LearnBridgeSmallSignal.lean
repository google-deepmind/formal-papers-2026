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

public import Papers.quantum_learning_and_measurement.LearnBridgeContrastStable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Estimating a pair of weak integrated field vectors with the parity settings
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Stationary.Dual

namespace Path

variable (u v : Path ι) (P : Spectrum ι M) (g : ι → ℝ)

theorem dot_norm :
    ‖u.dot v P g‖ ≤ (‖u.shift P g‖^2 + ‖v.shift P g‖^2)/2 :=
  (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u.shift P g‖ - ‖v.shift P g‖)])

theorem weak (hu : ‖u.shift P g‖ ≤ 1 / 4) (hv : ‖v.shift P g‖ ≤ 1 / 4) :
    Inverse.Small (u.common v P g) (u.dot v P g) := by
  have hh : (‖u.shift P g‖^2 + ‖v.shift P g‖^2)/2 ≤ 1/16 :=
    by nlinarith [norm_nonneg (u.shift P g),norm_nonneg (v.shift P g)]
  refine ⟨?_,?_,(u.dot_norm v P g).trans hh⟩
  · rw [u.common_norm]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  rw [u.common_norm,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) zero_le_two

theorem estimate (hu : ‖u.shift P g‖ ≤ 1 / 4) (hv : ‖v.shift P g‖ ≤ 1 / 4)
    (E O : ℂ) :
    ‖Inverse.estimate E O - u.dot v P g‖ ≤ 8 *
      (‖O - u.contrast v P g true‖ + ‖u.contrast v P g true‖ * ‖E - u.contrast v P g false‖) := by
  rw [odd_formula,even_formula]
  exact (u.weak v P g hu hv).stable _ _

theorem odd_bound (hu : ‖u.shift P g‖ ≤ 1 / 4) (hv : ‖v.shift P g‖ ≤ 1 / 4) :
    ‖u.contrast v P g true‖ ≤ ‖u.shift P g‖^2 + ‖v.shift P g‖^2 := by
  rw [odd_formula]
  exact (u.weak v P g hu hv).odd_high.trans
    (by linarith [u.dot_norm v P g,norm_nonneg (u.dot v P g)])

theorem mass_high : u.oddMass P g ≤ ‖u.shift P g‖^2 := by
  unfold oddMass
  linarith [Real.add_one_le_exp (-2 * ‖u.shift P g‖^2)]

theorem mass_low (hu : ‖u.shift P g‖ ≤ 1 / 4) :
    ‖u.shift P g‖^2 / 2 ≤ u.oddMass P g := by
  have hh : ‖u.shift P g‖^2 ≤ 1/2 := by nlinarith [norm_nonneg (u.shift P g)]
  suffices Real.exp (-2 * ‖u.shift P g‖^2) ≤ 1 - ‖u.shift P g‖^2 by
    unfold oddMass
    linarith
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖u.shift P g‖)]


end Path
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
