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

public import Papers.quantum_learning_and_measurement.ResetBridgeClock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp information bound on the phase process at every angle
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


open QuantumLearning.GuardedPhase Phase.UnitaryMemory
namespace Precision.Clock

variable {M : ℕ} {L : Set (List ℕ)} {t : ℝ}


theorem disk_path (t : ℝ) :
    X t = (1-Real.cos t) • channel 0 + Real.cos t • channel 1 +
      Real.sin t • phaseDerivative 1 := by
  rw [X,spin,Complex.exp_ofReal_mul_I,← disk_affine]
  simp [mul_comm]

theorem disk_slope (t : ℝ) :
    D t = Real.sin t • channel 0 + (-Real.sin t) • channel 1 +
      Real.cos t • phaseDerivative 1 := by
  rw [D,channel,channel,phaseDerivative,← scaled_smul,← scaled_smul,← scaled_smul,
    ← scaled_add,← scaled_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [slope,spin,Complex.exp_ofReal_mul_I,correlation,direction]

theorem derivative (t : ℝ) : HasDerivAt X (D t) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  rw [funext disk_path,disk_slope]
  simpa only [neg_neg] using
    (((hc.const_sub 1).smul_const (channel 0)).fun_add
      (hc.smul_const (channel 1))).fun_add (hs.smul_const (phaseDerivative 1))

theorem kernel (t : ℝ) : respects (X t) (D t) := by
  intro G h
  have hz : (U t)ᴴ * G = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc (U t),
      ← amplitude,h,mul_zero]
  have hh : Gᴴ * U t = 0 := by simpa using congrArg Matrix.conjTranspose hz
  rw [centered,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc (W t),
    hz,Matrix.mul_zero,Matrix.mul_zero,← Matrix.mul_assoc Gᴴ,hh,Matrix.zero_mul,Matrix.zero_mul,
        add_zero]

theorem one_bound (t : ℝ) : jOne channelSpace (X t) (D t) ≤ 1 := by
  apply csSup_le (oneValues_nonempty channel_traceless _ _)
  rintro _ ⟨m,H,hh,ht,rfl⟩
  refine (oneFisher_le (amplitude t) (centered t) hh).trans_eq ?_
  have h := disk_proc (show ‖-spin t‖ ≤ 1 by rw [norm_neg,norm_spin])
  rw [energy,rp_smul,rp_comm,ht.rp_eq h]
  norm_num

theorem all_bound (M : ℕ) (t : ℝ) : jAll channelSpace M (X t) (D t) ≤ (M:ℝ)^2 := by
  refine (jAll_crude channel_traceless (valid t) (amplitude t) ⟨W t,centered t⟩ M).trans ?_
  exact mul_le_of_le_one_right (sq_nonneg _) (one_bound t)

end Precision.Clock
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
