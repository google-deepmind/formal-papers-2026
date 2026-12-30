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

public import Papers.quantum_learning_and_measurement.ResetBridgeFringePOVM

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetric logarithmic derivative on the open disk
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


/-- `observable` is given by `!![-(c : ℂ),g;conj g,-(c : ℂ)]`. -/
def observable (g : ℂ) (c : ℝ) : Mat Q :=
  !![-(c : ℂ),g;conj g,-(c : ℂ)]

/-- `sld` is given by `observable (normal z u) (correction z u)`. -/
def sld (z u : ℂ) := observable (normal z u) (correction z u)

theorem observable_hermitian (g : ℂ) (c : ℝ) : (observable g c).IsHermitian := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [observable]

theorem observable_identity (g z : ℂ) :
    observable g (g*z).re * state z + state z * observable g (g*z).re =
    (2:ℝ) • differential (conj g - ((g*z).re : ℂ)*z) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [observable,state,differential,correlation,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.real_smul] <;> ring

theorem sld_equation (hz : ‖z‖ < 1) (u : ℂ) :
    sld z u * state z + state z * sld z u = (2:ℝ) • differential u := by
  have h := observable_identity (normal z u) z
  have he : conj (normal z u) - (correction z u : ℂ)*z = u := by
    simp [normal]
  rw [correction_eq hz,he] at h
  exact h

theorem sld_value (z u : ℂ) : rp (sld z u) (differential u) = value z u := by
  rw [sld,state_velocity (observable_hermitian _ _)]
  exact aligned _ _

theorem sld_square (hz : ‖z‖ < 1) (u : ℂ) :
    rp (sld z u * sld z u) (state z) = value z u := by
  let L := sld z u
  have h := congrArg (rp L) (sld_equation hz u)
  rw [rp_add,rp_smul,sld_value] at h
  have he : rp L (state z * L) = rp (L*L) (state z) := by
    rw [rp,rp,trace_mul_comm,Matrix.mul_assoc,trace_mul_comm]
  change rp L (L * state z) + rp L (state z * L) = _ at h
  rw [he,show rp L (L*state z) = rp (L*L) (state z) by rw [rp,rp,Matrix.mul_assoc]] at h
  exact (by linarith only [h] : rp (L*L) (state z) = value z u)

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
