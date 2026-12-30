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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputStart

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

theorem common_circuit (hm : 2 ≤ m) :
    ∃ (z w : ℕ) (R : Schedule Qubit Qubit Qubit m) (T : Schedule Qubit Unit Qubit m),
      Flexible Qubit Qubit (fun _ => z) R ∧ Flexible Qubit Qubit (fun _ => w) T ∧
      (∀ V, Vᴴ * V = 1 → sameGate R V = choiOp (echoTwo m V)) ∧
      (∀ V, source (sameGate T V) = echoTwoPlus (sameGate R V)) ∧
      ∀ (k : ℕ) (δ : ℝ), 0 < k → 0 ≤ δ →
        (∀ S : Simulator Qubit Unit Qubit, ∃ V, Around 1 δ V ∧
          stateScale m k δ / 38880 ≤ traceNorm (copies k (source (S.install m 1 V)) -
            copies k (source (sameGate T V))) / 2) ∧
        (∀ S : Simulator Qubit Qubit Qubit, ∃ V, Around 1 δ V ∧
          channelScale m k δ / 38880 ≤
            distance (many k (S.install m 1 V)) (many k (sameGate R V))) := by
  obtain ⟨z,w,R,T,hr,ht,he,hp⟩ := paired_layout (two_rotations m) (by omega)
  have hu (V : Mat Qubit) (hv : Vᴴ * V = 1) : sameGate R V = choiOp (echoTwo m V) := by
    rw [he,padded_reduced _ (powered_unitary hv _)]
    rfl
  refine ⟨z,w,R,T,hr,ht,hu,hp,fun k δ hk hd => ⟨fun S => ?_,fun S => ?_⟩⟩
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_state hm hk hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [hp,hu V hv,echoTwoPlus_choi]
    exact hh
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_channel hm hk hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [hu V hv]
    exact hh

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
