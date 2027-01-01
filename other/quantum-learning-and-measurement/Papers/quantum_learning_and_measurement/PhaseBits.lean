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

public import Papers.quantum_learning_and_measurement.PhaseReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One returned bit per independent laboratory

Each laboratory uses the controlled tester once and measures its own
qubit. We pull each of the two effects back through the diagonal Kraus
operators. The off-diagonal entry of the signed observable is precisely
the device overlap times the chosen phase.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate


/-- `bitSign` is given by `if x then -1 else 1`. -/
def bitSign (x : Bool) : ℂ := if x then -1 else 1

theorem bitSign_square (x : Bool) : bitSign x * bitSign x = 1 := by
  cases x <;> simp [bitSign]

variable {E : Type} [Fintype E] {A : Bool → E → ℂ} {u : ℂ}

/-- `localBit` is given by `∑ e, (controlled A e)ᴴ * phaseEffect (bitSign x * u) * controlled A
e`. -/
def localBit (A : Bool → E → ℂ) (u : ℂ) (x : Bool) : Qub :=
  ∑ e, (controlled A e)ᴴ * phaseEffect (bitSign x * u) * controlled A e

theorem localBit_entry (A : Bool → E → ℂ) (u : ℂ) (x i j : Bool) :
    localBit A u x i j = overlapEntry A i j * phaseEffect (bitSign x * u) i j := by
  rw [localBit,Matrix.sum_apply,overlapEntry,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp [controlled,Matrix.mul_apply,diagonal_apply]
  ring

theorem localBit_psd (A : Bool → E → ℂ) (hu : u * conj u = 1) (x : Bool) :
    (localBit A u x).PosSemidef := by
  have h : bitSign x * u * conj (bitSign x * u) = 1 := by
    cases x <;> simp [bitSign,hu]
  rw [localBit,← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun e _ => (Matrix.PosSemidef.conjTranspose_mul_mul_same
    (phaseEffect_psd h) (controlled A e)).nonneg

theorem localBit_total (ha : UnitArms A) (u : ℂ) :
    ∑ x, localBit A u x = 1 := by
  ext i j
  rw [Matrix.sum_apply,Fintype.sum_bool,localBit_entry,localBit_entry]
  cases i <;> cases j <;> simp [phaseEffect,fringe,bitSign,ha _] <;> ring

/-- `signedBit` is given by `∑ x, bitSign x • localBit A u x`. -/
def signedBit (A : Bool → E → ℂ) (u : ℂ) : Qub :=
  ∑ x, bitSign x • localBit A u x

theorem signedBit_entry (A : Bool → E → ℂ) (u : ℂ) (i j : Bool) :
    signedBit A u i j = if i = j then 0 else
      if i then conj (u * overlapEntry A false true) else u * overlapEntry A false true := by
  rw [signedBit,Matrix.sum_apply,Fintype.sum_bool,Matrix.smul_apply,Matrix.smul_apply,
    localBit_entry, localBit_entry]
  cases i <;> cases j <;>
    simp [bitSign,phaseEffect,fringe,overlapEntry_adj A false true] <;> ring

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
