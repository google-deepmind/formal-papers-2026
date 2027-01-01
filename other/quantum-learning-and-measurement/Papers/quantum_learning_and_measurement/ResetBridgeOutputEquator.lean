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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPauliZ

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}

/-- `sigmaX` is given by `!![0,1;1,0]`. -/
def sigmaX : Mat Qubit := !![0,1;1,0]

/-- `sigmaY` is given by `!![0,-Complex.I;Complex.I,0]`. -/
def sigmaY : Mat Qubit := !![0,-Complex.I;Complex.I,0]

/-- `equator` is given by `!![0,conj z;z,0]`. -/
def equator (z : ℂ) : Mat Qubit := !![0,conj z;z,0]

theorem equator_pauli (z : ℂ) : equator z = (z.re : ℂ) • sigmaX + (z.im : ℂ) • sigmaY := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [equator,sigmaX,sigmaY,Complex.ext_iff]

theorem equator_hermitian (z : ℂ) : (equator z).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [equator]

theorem equator_basis (z : ℂ) :
    echoBasis z * echoPauliZ * (echoBasis z)ᴴ = equator z := by
  rw [echoBasis,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num [equator,echoPauliZ] <;> ring

theorem equator_turn (hz : ‖z‖ = 1) (k : ℕ) (t : ℝ) :
    echoGroup k z (echoZ t) = turn (equator z) ((k:ℝ)*t) := by
  rw [echoGroup,echoZ_pow,← pauli_z,← equator_basis z,turn_conj _ (echoBasis_unitary hz)]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
