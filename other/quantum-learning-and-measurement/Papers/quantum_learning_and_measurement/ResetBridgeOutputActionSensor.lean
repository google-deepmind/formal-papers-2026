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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputGateTest
public import Papers.quantum_learning_and_measurement.StopBridgeFullCounts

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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}
open Operations.Queries

theorem adjoint_sensor (hf : Sensor f A) :
    Sensor (fun θ => (f θ)ᴴ) (fun i => (A i)ᴴ) := by
  refine ⟨congrArg Matrix.conjTranspose hf.nominal,fun θ => ?_,fun i => dagger_diff (hf.diff i)⟩
  rw [conjTranspose_conjTranspose,reverse_unit (hf.unitary _)]

theorem transpose_sensor (hf : Sensor f A) :
    Sensor (fun θ => (f θ)ᵀ) (fun i => (A i)ᵀ) := by
  refine ⟨congrArg Matrix.transpose hf.nominal,fun θ => ?_,fun i => ?_⟩
  · rw [transpose_conjTranspose,← conjTranspose_transpose,← Matrix.transpose_mul,
      reverse_unit (hf.unitary _),Matrix.transpose_one]
  exact matrix_action (transposeMap n) (hf.diff i)

theorem conjugate_sensor (hf : Sensor f A) :
    Sensor (fun θ => (f θ).map star) (fun i => (A i).map star) := by
  simpa only [conjTranspose_transpose] using transpose_sensor (adjoint_sensor hf)

theorem gate_counts_iff {g : (Fin p → ℝ) → Mat n} {B : Axis p → Mat n}
    (hg : Sensor g B) :
    m ∈ gateCounts f g ↔ Joint m f (gateOp (g 0)) (gateDelta B) := by
  rw [joint_iff]
  simp only [gateCounts,Set.mem_ofPred_eq,Requests,gate_diff hg]
  constructor
  · rintro ⟨h,_,K,hk,hz,hd⟩
    exact ⟨h,_,K,hk,LinearMap.ext fun X => (hz X).trans (gate_eval _ X).symm,hd⟩
  rintro ⟨h,_,K,hk,hz,hd⟩
  exact ⟨h,_,K,hk,fun X => (LinearMap.congr_fun hz X).trans (gate_eval _ X),hd⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
