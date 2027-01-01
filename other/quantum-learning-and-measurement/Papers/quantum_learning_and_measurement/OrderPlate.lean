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

public import Papers.quantum_learning_and_measurement.OrderMasks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matrix coordinates before averaging over identical slots
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `flipBits` is given by `![7,6,5,4,3,2,1,0]`. -/
def flipBits : Ix → Ix := ![7,6,5,4,3,2,1,0]
/-- `turn` is given by `![0,2,4,6,1,3,5,7]`. -/
def turn : Ix → Ix := ![0,2,4,6,1,3,5,7]
/-- `firstTwo` is given by `![0,1,4,5,2,3,6,7]`. -/
def firstTwo : Ix → Ix := ![0,1,4,5,2,3,6,7]

/-- `Reflects` is given by `∀ i j, F i j = F (flipBits j) (flipBits i)`. -/
def Reflects (F : CM) := ∀ i j, F i j = F (flipBits j) (flipBits i)
/-- `Cyclic` is given by `∀ i j, F i j = F (turn i) (turn j)`. -/
def Cyclic (F : CM) := ∀ i j, F i j = F (turn i) (turn j)
/-- `Exchanged` is given by `∀ i j, F i j = F (firstTwo i) (firstTwo j)`. -/
def Exchanged (F : CM) := ∀ i j, F i j = F (firstTwo i) (firstTwo j)
/-- `Last` is given by `∀ i j, low i ≠ low j → F i j = 0`. -/
def Last (F : CM) := ∀ i j, low i ≠ low j → F i j = 0
/-- `Diag` is given by `∀ i j, i ≠ j → F i j = 0`. -/
def Diag (F : CM) := ∀ i j, i ≠ j → F i j = 0

/-- `plate` has type `CM` in matrix coordinates before averaging over identical slots. -/
def plate (a b c d : ℝ) (x y z : ℂ) : CM :=
  !![a, conj x, conj y, 0, conj z, 0, 0, 0;
     x, b, 0, -conj y, 0, -conj z, 0, 0;
     y, 0, c, -conj x, 0, 0, -conj z, 0;
     0, -y, -x, d, 0, 0, 0, conj z;
     z, 0, 0, 0, d, -conj x, -conj y, 0;
     0, -z, 0, 0, -x, c, 0, conj y;
     0, 0, -z, 0, -y, 0, b, conj x;
     0, 0, 0, z, 0, y, x, a]

theorem plate_full (a b : ℝ) (t : ℂ) : plate a b b b t t t = shape true a b b t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plate,shape,ends,lone,rest,edges,lower3,toC_apply]

theorem plate_last (a b c : ℝ) (t : ℂ) : plate a b c c 0 t t = shape false a b c t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plate,shape,ends,lone,rest,edges,lower2,toC_apply]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
