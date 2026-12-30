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

public import Papers.quantum_learning_and_measurement.EchoObstructQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact commutator multiplication

The off-diagonal entry has a purely imaginary square.  This gives the
state and channel the same real observable component.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexConjugate

/-- `echoC` is given by `⟨1 - 2*y^2, -(2*y*(1-y))⟩`. -/
def echoC (y : ℝ) : ℂ := ⟨1 - 2*y^2, -(2*y*(1-y))⟩

/-- `echoD` is given by `⟨-2 * Real.sin u^3 * Real.cos u, 2 * Real.sin u^3 * Real.cos u⟩`. -/
def echoD (u : ℝ) : ℂ :=
  ⟨-2 * Real.sin u^3 * Real.cos u, 2 * Real.sin u^3 * Real.cos u⟩

theorem echoComm_eq (u : ℝ) :
    let c := echoC (Real.sin u ^ 2)
    let d := echoD u
    echoComm u = !![c,d; -conj d,conj c] := by
  have h := Real.cos_sq_add_sin_sq u
  dsimp only
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoComm, echoX, echoY,
      echoC, echoD, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)*h
  · linear_combination -(2 * Real.sin u ^ 2)*h
  · ring
  · ring
  · ring
  · ring
  · linear_combination (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)*h
  · linear_combination (2 * Real.sin u ^ 2)*h

theorem echoD_sq (u : ℝ) :
    let y := Real.sin u ^ 2
    echoD u ^ 2 = (⟨0, -(8*y^3*(1-y))⟩ : ℂ) := by
  dsimp only
  apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoD, pow_two]
  · linear_combination -(8 * Real.sin u ^ 6) * Real.cos_sq_add_sin_sq u

theorem echoD_abs_sq (u : ℝ) :
    let y := Real.sin u ^ 2
    ‖echoD u‖^2 = 8*y^3*(1-y) := by
  dsimp only
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoD]
  linear_combination (8 * Real.sin u ^ 6) * Real.cos_sq_add_sin_sq u

theorem echoChannel_formula (u : ℝ) :
    echoChannelObs (echoComm u) = echoC (Real.sin u ^ 2) ^ 2 := by
  rw [echoComm_eq]
  simp [echoChannelObs, echoChoi, choiOp, vecMulVec, choiKet, pow_two]

theorem echoState_formula (u : ℝ) :
    echoStateObs (echoComm u) = echoC (Real.sin u ^ 2) ^ 2 - echoD u ^ 2 := by
  rw [echoComm_eq]
  simp [echoStateObs, echoPlusOut, echoPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]
  ring

theorem echoChannel_norm (u : ℝ) :
    let y := Real.sin u ^ 2
    ‖echoChannelObs (echoComm u)‖ = 1 - 8*y^3*(1-y) := by
  dsimp only
  rw [echoChannel_formula, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [-Complex.ofReal_sin, echoC]
  ring

/-- `echoTarget` is given by `if state then echoStateObs (echoComm u) else echoChannelObs
(echoComm u)`. -/
def echoTarget (state : Bool) (u : ℝ) : ℂ :=
  if state then echoStateObs (echoComm u) else echoChannelObs (echoComm u)

theorem echoTarget_re (state : Bool) (u : ℝ) :
    let y := Real.sin u ^ 2
    (echoTarget state u).re = 1 - 8*y^2 + 8*y^3 := by
  cases state <;> simp only [echoTarget, echoState_formula, echoChannel_formula, echoD_sq] <;>
    simp [-Complex.ofReal_sin, echoC, pow_two] <;> ring

theorem echoTarget_im (state : Bool) (u : ℝ) :
    let y := Real.sin u ^ 2;
    -(echoTarget state u).im = 4*y*(1-y)* (1 - (if state then 4 else 2)* y^2) := by
  cases state <;> simp only [echoTarget, echoState_formula, echoChannel_formula, echoD_sq] <;>
    simp [-Complex.ofReal_sin, echoC, pow_two] <;> ring

theorem echoTarget_zero (state : Bool) : echoTarget state 0 = 1 := by
  apply Complex.ext <;> simp [echoTarget_re, show (echoTarget state 0).im = 0 by
    simpa using echoTarget_im state 0]


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
