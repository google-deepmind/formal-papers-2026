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

public import Papers.quantum_learning_and_measurement.OrderTraceTotal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Permutation of complete channel slots and restriction to the phase channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- `permutePins` is given by `cycleIx.prodCongr cycleIx`. -/
def permutePins : Triple ≃ Triple := cycleIx.prodCongr cycleIx
/-- `relabel3` is given by `G.submatrix permutePins permutePins`. -/
def relabel3 (G : Mat Triple) := G.submatrix permutePins permutePins
/-- `relabelLab` is given by `B.submatrix id permutePins`. -/
def relabelLab (B : Matrix Lab Triple ℂ) := B.submatrix id permutePins

theorem relabel_tensor (X Y Z : Device) : relabel3 (tensor3 X Y Z) = tensor3 Z X Y := by
  ext i j
  simp only [relabel3, Matrix.submatrix_apply,tensor3,ports,Matrix.of_apply]
  have t (k : Triple) : permutePins k = (turn k.1, turn k.2) := rfl
  simp only [t,(bits _).1,(bits _).2.1,(bits _).2.2.1]
  ring

theorem whole_rotate (G : Mat Triple) (X Y Z : Device) :
    (relabel3 G * tensor3 X Y Z).trace = (G * tensor3 Y Z X).trace := by
  rw [← relabel_tensor Y Z X,relabel3,relabel3,
    Matrix.submatrix_mul_equiv G _ permutePins permutePins permutePins]
  exact permutePins.sum_comp fun i => (G * tensor3 Y Z X) i i

theorem relabel_gram (B : Matrix Lab Triple ℂ) :
    (relabelLab B)ᴴ * relabelLab B = relabel3 (Bᴴ * B) := by
  ext i j
  simp [relabelLab,relabel3,Matrix.mul_apply]

theorem relabel_copy (B : Matrix Lab Triple ℂ) :
    relabelLab B * copyBasis Ix = cols (B * copyBasis Ix) := by
  ext i j
  simp [Matrix.mul_apply,copyBasis,mul_ite,cols,relabelLab]
  rfl

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
