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

public import Papers.quantum_learning_and_measurement.ParityGateBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two diagonal mixtures and their Pauli decomposition
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `wire` is given by `fun u => A u.1 u.2`. -/
def wire (A : G) : Port → ℂ := fun u => A u.1 u.2
/-- `ket` is given by `fun u => wire A u.1 * wire B u.2`. -/
def ket (A B : G) : KetPair := fun u => wire A u.1 * wire B u.2
/-- `cross` is given by `vecMulVec x (star y)`. -/
def cross {α : Type} (x y : α → ℂ) : Mat α := vecMulVec x (star y)
/-- `pureChoi` is given by `cross x x`. -/
def pureChoi {α : Type} (x : α → ℂ) := cross x x
/-- `signal` is given by `ket (pair i).1 (pair i).2`. -/
def signal (i : Label) := ket (pair i).1 (pair i).2
/-- `chan` is given by `pureChoi (signal i)`. -/
def chan (i : Label) := pureChoi (signal i)

lemma cross_apply {α : Type} (x y : α → ℂ) (u v) :
    cross x y u v = x u * star (y v) := rfl

lemma pure_pos {α : Type} (x : α → ℂ) : (pureChoi x).PosSemidef :=
  posSemidef_vecMulVec_self_star _

lemma add_outer {α : Type} (x y : α → ℂ) :
    pureChoi (x+y) = pureChoi x + pureChoi y + cross x y + cross y x := by
  ext i j
  simp only [pureChoi,cross_apply,Matrix.add_apply,Pi.add_apply,star_add]
  ring

lemma sub_outer {α : Type} (x y : α → ℂ) :
    pureChoi (x-y) = pureChoi x + pureChoi y - cross x y - cross y x := by
  ext i j
  simp only [pureChoi,cross_apply,Matrix.sub_apply,Matrix.add_apply,Pi.sub_apply,star_sub]
  ring

lemma polarization {α : Type} (x y : α → ℂ) :
    pureChoi ((1/2:ℂ) • (x-y)) + pureChoi ((1/2:ℂ) • (x+y)) =
      (1/2:ℂ) • (pureChoi x + pureChoi y) := by
  ext i j
  simp [pureChoi,cross_apply]
  ring

lemma pq_components :
    ket P Q = (1/2:ℂ) • ((ket X X - ket Y Y) - (ket X Y - ket Y X)) ∧
    ket Q P = (1/2:ℂ) • ((ket X X - ket Y Y) + (ket X Y - ket Y X)) := by
  constructor <;> funext z <;>
    simp only [ket,wire,P,Q,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Pi.smul_apply,
      Pi.sub_apply,Pi.add_apply,smul_eq_mul] <;>
    rw [mul_mul_mul_comm,← pow_two,tau_square] <;> ring

lemma pq_dyads :
    pureChoi (ket P Q) + pureChoi (ket Q P) =
    (1/2:ℂ) • (pureChoi (ket X X - ket Y Y) + pureChoi (ket X Y - ket Y X)) := by
  rw [pq_components.1,pq_components.2,polarization]

end QuantumLearning.SwitchParity


end

end Papers.quantum_learning_and_measurement
