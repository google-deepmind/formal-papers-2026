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

public import Papers.quantum_learning_and_measurement.DustEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An exact energy integral and a rigorous remainder in the area ratio
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


variable {E : ℝ → ℂ}

theorem impulse_cont (h : Continuous E) : Continuous (impulse E) :=
  continuous_iff_continuousAt.mpr fun t => (impulse_deriv h t).continuousAt

theorem identity_energy (he : Continuous E) (T : ℝ) :
    energy E T = ‖shear E T‖^2/2 - (twice E T).re := by
  let Φ := fun t => deficit E t + (T-t)*change E t
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt Φ ((T-t)*‖impulse E t‖^2) t := by
    intro t _
    have hp := (deficit_rate he t).fun_add
      (((hasDerivAt_id' t).const_sub T).fun_mul (change_rate he t))
    convert hp using 1
    ring
  have hc : Continuous (fun t => (T-t)*‖impulse E t‖^2) :=
    (continuous_const.sub continuous_id).mul ((impulse_cont he).norm.pow 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have h0 : Φ 0 = 0 := by simp [Φ,deficit,twice,evolve,change,shear,impulse]
  rw [h0,sub_zero] at h
  simpa only [energy,Φ,sub_self,zero_mul,add_zero,deficit] using! h

theorem focusing_error :
    |detPlane - (1-2*energy earth finish)| ≤ 11/10^96 := by
  rw [identity_energy earth_continuous]
  convert jacobian_error using 1
  congr 1
  ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
