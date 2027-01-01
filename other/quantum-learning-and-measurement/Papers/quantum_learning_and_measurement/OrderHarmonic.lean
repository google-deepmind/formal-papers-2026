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

public import Papers.quantum_learning_and_measurement.OrderReduced
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The phase path and its Hamming-weight commutator
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `phasePath` is given by `(3/4:ℂ) * Complex.exp (x*Complex.I)`. -/
def phasePath (x : ℝ) := (3/4:ℂ) * Complex.exp (x*Complex.I)

/-- `letterWeight` is given by `(i.val : ℂ)`. -/
def letterWeight (i : Fin 2) := (i.val : ℂ)
/-- `bitValue` is given by `if i = j then 1 else 3/4`. -/
def bitValue (i j : Fin 2) : ℚ := if i = j then 1 else 3/4

theorem letter_phase (x : ℝ) (i j : Fin 2) :
    qubit (phasePath x) i j =
    (bitValue i j:ℂ)*Complex.exp (x*Complex.I*(letterWeight i - letterWeight j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [phasePath,qubit,letterWeight,bitValue,← Complex.exp_conj,map_ofNat]

theorem weight_bits (i : Ix) :
    (weight i:ℂ) = letterWeight (high i) + letterWeight (mid i) + letterWeight (low i) := by
  fin_cases i <;> norm_num [weight,high,mid,low,letterWeight]

theorem corr_bits (i j : Ix) :
    corr i j = bitValue (high i) (high j) * bitValue (mid i) (mid j) *
      bitValue (low i) (low j) := by
  have p : ∀ i j : Ix, corr i j + (0:ℚ) =
      bitValue (high i) (high j) * bitValue (mid i) (mid j) *
      bitValue (low i) (low j) + 0 := by decide +kernel
  simpa only [add_zero] using p i j

theorem product_phase (x : ℝ) (i j : Ix) :
    state3 (phasePath x) (phasePath x) (phasePath x) i j =
      phaseState i j * Complex.exp ((x:ℂ)*Complex.I*((weight i:ℂ)-weight j)) := by
  rw [state3,Matrix.of_apply,letter_phase,letter_phase,letter_phase,
    phaseState,toC_apply,corr_bits,weight_bits,weight_bits]
  push_cast
  rw [show (x:ℂ)*Complex.I*(letterWeight (high i) + letterWeight (mid i) + letterWeight (low i)
      - (letterWeight (high j) + letterWeight (mid j) + letterWeight (low j))) =
      x*Complex.I*(letterWeight (high i) - letterWeight (high j))
      + x*Complex.I*(letterWeight (mid i) - letterWeight (mid j))
      + x*Complex.I*(letterWeight (low i) - letterWeight (low j)) by ring,
    Complex.exp_add,Complex.exp_add]
  ring

theorem phase_origin : state3 (phasePath 0) (phasePath 0) (phasePath 0) = phaseState := by
  ext i j
  rw [product_phase]
  simp

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
