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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputResetLoss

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
variable {M : Matrix (b × h) (Slots m n) ℂ}
  {L : Matrix (n × r) Unit ℂ}
  {J : Matrix ((b × h) × Fin m) (n × r) ℂ}
  {τ : Mat (b × h)}

omit [DecidableEq b] [DecidableEq n] [Fintype b] in
theorem fixed_input (M : Matrix b (Slots m n) ℂ) (V : Mat n) :
    act (channelOutput (dummy M) V) (basisKet ()) = echoState M V := by
  rw [channelOutput_act,dummy_slice]
  change echoState ((1:ℂ) • M) V = _
  rw [one_smul]

theorem fixed_read (hd : Dilation (dummy M) U L J) (hm : 0 < m)
    (ht : JointTester (fun _ : Unit => Mᴴ * M))
    (hu : Uᴴ * U = 1) (hτ : τ.PosSemidef ∧ τ.trace = 1) (V : Mat n) :
    installed (machine hd hm (dummy_test ht) hu hτ) m U V =
      omitEnv (channelMap (mixedPath U L J τ V) (outerKet (basisKet ()))) := by
  let S := machine hd hm (dummy_test ht) hu hτ
  have hw : S.branch (pureGate m U V) =
      compose channelOmit (mixedPath U L J τ V) := by
    funext i
    exact Matrix.mul_assoc _ _ _
  have hi : outerKet (basisKet ()) = 1 := by
    ext i j
    simp [outerKet,Matrix.vecMulVec_apply,basisKet]
  change source (Radius.operator (S.branch (pureGate m U V))) = _
  rw [source_operator,hw,hi]
  change channelMap (compose channelOmit (mixedPath U L J τ V)) 1 = _
  rw [Radius.map_compose,omission]

omit [DecidableEq b] [DecidableEq h] in
theorem nominal_state (ht : JointTester (fun _ : Unit => Mᴴ * M)) (hu : Uᴴ * U = 1) :
    (outerKet (echoState M U)).PosSemidef ∧ (outerKet (echoState M U)).trace = 1 :=
  ⟨outer_positive _,by rw [outer_normal,echoState_unit ht hu,one_pow,Complex.ofReal_one]⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
