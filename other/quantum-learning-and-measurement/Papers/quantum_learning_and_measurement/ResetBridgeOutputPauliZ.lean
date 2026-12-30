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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputFixedUniform
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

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

/-- `turn` is given by `exp (((t:ℂ) * Complex.I) • H)`. -/
def turn (H : Mat Qubit) (t : ℝ) := exp (((t:ℂ) * Complex.I) • H)

theorem exp_coordinate (v : Qubit → ℂ) (i : Qubit) :
    exp v i = Complex.exp (v i) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Qubit => ℂ) i) (continuous_apply i) v

theorem pauli_z (t : ℝ) : turn echoPauliZ t = echoZ t := by
  let v : Qubit → ℂ := ![(t:ℂ)*Complex.I, (-(t:ℂ))*Complex.I]
  have hv : ((t:ℂ) * Complex.I) • echoPauliZ = Matrix.diagonal v := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [v,echoPauliZ]
  rw [turn,hv,Matrix.exp_diagonal]
  ext i j : 1
  rw [Matrix.diagonal_apply,exp_coordinate]
  fin_cases i <;> fin_cases j <;> simp [v,echoZ,Complex.exp_mul_I,-neg_mul]
  ring

theorem turn_conj (H : Mat Qubit) (hu : Xᴴ * X = 1) (t : ℝ) :
    turn (X * H * Xᴴ) t = X * turn H t * Xᴴ := by
  let Y : (Mat Qubit)ˣ := ⟨X,Xᴴ,mul_eq_one_comm.mp hu,hu⟩
  rw [turn,turn,← Matrix.smul_mul,← Matrix.mul_smul]
  exact Matrix.exp_units_conj Y _

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
