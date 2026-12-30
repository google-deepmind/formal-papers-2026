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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictUniform
public import Papers.quantum_learning_and_measurement.LearnBridgeMinimax
public import Papers.quantum_learning_and_measurement.ResetBridgeHermitianNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}

/-- `arrange` is given by `Z.submatrix e e`. -/
def arrange (e : U ≃ T) (Z : Mat T) : Mat U := Z.submatrix e e

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma reverse (e : U ≃ T) (Z : Mat T) : arrange e.symm (arrange e Z) = Z := by
  ext i j
  simp [arrange]

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma injective (e : U ≃ T) : Function.Injective (arrange e) :=
  Function.LeftInverse.injective (reverse e)

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma arrange_pos (e : U ≃ T) (Z : Mat T) :
    (arrange e Z).PosSemidef ↔ Z.PosSemidef := Matrix.posSemidef_submatrix_equiv e

omit [Fintype T] [Nonempty T] [Fintype U] [Nonempty U] in
lemma arrange_one (e : U ≃ T) : arrange e 1 = 1 := Matrix.submatrix_one_equiv e

omit [DecidableEq T] [Nonempty T] [DecidableEq U] [Nonempty U] in
lemma arrange_trace (e : U ≃ T) (Z : Mat T) : (arrange e Z).trace = Z.trace :=
  e.sum_comp (fun i => Z i i)

omit [DecidableEq T] [Nonempty T] [DecidableEq U] [Nonempty U] in
lemma arrange_rp (e : U ≃ T) (Z W : Mat T) :
    rp (arrange e Z) (arrange e W) = rp Z W := by
  rw [rp,rp,arrange,arrange,Matrix.submatrix_mul_equiv]
  exact congrArg Complex.re (arrange_trace e _)

omit [Fintype T] [DecidableEq T] [Nonempty T] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma arrange_sum (e : U ≃ T) (H : Ω → Mat T) :
    arrange e (∑ i, H i) = ∑ i, arrange e (H i) := by
  ext i j
  simp only [arrange,submatrix_apply,Matrix.sum_apply]

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
