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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRun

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

theorem state_run (hm : 2 ≤ m) (hk : 0 < k) (hd : 0 ≤ δ) :
    stateScale m k δ / 38880 ≤ stateRun m k δ ∧
      stateRun m k δ ≤ 3/2 * stateScale m k δ := by
  unfold stateRun
  apply Radius.minimax
  · intro e
    exact ⟨e.U,e.unitary,by simpa using hd⟩
  · intro e S V
    exact ⟨div_nonneg (norm_nonneg' _) (by norm_num),
      (installed_valid S m e.unitary V.property.1).bound
        (e.experiment.valid V.property.1).state k⟩
  · obtain ⟨_,w,_,T,_,ht,_,_,hh⟩ := common_circuit hm
    let e : StateRun m := { D := Qubit, B := Qubit, U := 1, unitary := by simp
                            cap := fun _ => w, R := T, experiment := ht }
    refine ⟨e,fun S => ?_⟩
    obtain ⟨V,hv,hb⟩ := (hh k δ hk hd).1 S
    exact ⟨⟨V,hv⟩,hb⟩
  · intro e
    obtain ⟨S,_,_,h⟩ := e.experiment.state_radius e.unitary
    exact ⟨S,fun V => h k δ V.val V.property.1 V.property.2⟩

theorem channel_run (hm : 2 ≤ m) (hk : 0 < k) (hd : 0 ≤ δ) :
    channelScale m k δ / 38880 ≤ channelRun m k δ ∧
      channelRun m k δ ≤ 3/2 * channelScale m k δ := by
  unfold channelRun
  apply Radius.minimax
  · intro e
    exact ⟨e.U,e.unitary,by simpa using hd⟩
  · intro e S V
    exact ⟨distance_nonneg _ _,
      distance_many_le (S.install_valid m e.unitary V.property.1)
        (e.experiment.valid V.property.1) k⟩
  · obtain ⟨z,_,R,_,hr,_,_,_,hh⟩ := common_circuit hm
    let e : ChannelRun m := { D := Qubit, A := Qubit, B := Qubit, U := 1, unitary := by simp
                              cap := fun _ => z, R := R, experiment := hr }
    refine ⟨e,fun S => ?_⟩
    obtain ⟨V,hv,hb⟩ := (hh k δ hk hd).2 S
    exact ⟨⟨V,hv⟩,hb⟩
  · intro e
    obtain ⟨S,_,_,h⟩ := e.experiment.channel_radius e.unitary
    exact ⟨S,fun V => (h k δ V.val V.property.1 V.property.2).1⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
