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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTriple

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
open _root_.Papers.quantum_learning_and_measurement.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

theorem triple_state (hm : 2 ≤ m) (hd : 0 ≤ δ) (S : Simulator Qubit Unit Qubit) :
    ∃ t, triple m δ t ∧
      let V := turn echoPauliZ t
      min 1 (((m:ℝ)*δ)^2) / 1944 ≤
        traceNorm (source (S.install m 1 V) - echoPlusOut (echoTwo m V)) / 2 := by
  obtain ⟨t,ht,he⟩ := triple_error hm hd (source.comp S.transform)
    (fun V hv => (S.physical (unitary_channel V hv)).state)
  refine ⟨t,ht,?_⟩
  rw [reading,LinearMap.comp_apply,S.linear] at he
  let V := turn echoPauliZ t
  have hx := (S.install_valid m (U := 1) (by simp) (triple_ball hm hd ht).1).state.1
  have hh := he.trans (statistic_distance hx.isHermitian
    (echoPlusOut_psd (echoTwo m V)).isHermitian)
  change min 1 (((m:ℝ)*δ)^2) / 972 ≤
    2 * (traceNorm (source (S.install m 1 V) - echoPlusOut (echoTwo m V)) / 2) at hh
  linarith only [hh]

theorem triple_channel (hm : 2 ≤ m) (hd : 0 ≤ δ) (S : Simulator Qubit Qubit Qubit) :
    ∃ t, triple m δ t ∧
      let V := turn echoPauliZ t
      min 1 (((m:ℝ)*δ)^2) / 1944 ≤
        echoHalfDiamond (S.install m 1 V) (choiOp (echoTwo m V)) := by
  have hc (V : Mat Qubit) (hv : Vᴴ * V = 1) :
      Channel (S.transform (choiOp V)) := (S.physical (unitary_channel V hv)).channel
  obtain ⟨t,ht,he⟩ := triple_error hm hd (echoTwoPlus.comp S.transform)
    (fun V hv => ⟨echoTwoPlus_psd (hc V hv).1,echoTwoPlus_trace (hc V hv)⟩)
  refine ⟨t,ht,?_⟩
  rw [reading,LinearMap.comp_apply,S.linear,← echoTwoPlus_choi] at he
  let V := turn echoPauliZ t
  have hv : Vᴴ * V = 1 := (triple_ball hm hd ht).1
  have h := he.trans (statistic_channel (S.install_valid m (U := 1) (by simp) hv).channel
    (unitary_channel _ (echoTwo_unitary m hv)))
  change min 1 (((m:ℝ)*δ)^2) / 972 ≤
    2 * echoHalfDiamond (S.install m 1 V) (choiOp (echoTwo m V)) at h
  linarith only [h]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
