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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputProper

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
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
open Reuse.Records

omit [DecidableEq b] in
theorem response_trace (M : StopBridge.Operation (Entry n a) b)
    (V : Mat n) (X : Mat a) :
    (M.push (input V X)).trace = (read V (key (action M.op)) * X).trace := by
  rw [← action_map,read_key,channelMap,Matrix.sum_mul,trace_sum,trace_sum]
  exact Finset.sum_congr rfl fun i _ => trace_mul_cycle _ _ _

omit [DecidableEq b] in
theorem proper_channel [Nonempty n] {C : Mat (Branch n a b)} (hp : C.PosSemidef) :
    Normal (traceOut C) ↔
    ∀ {κ : Type} [Fintype κ] (Z : κ → Mat n), ∑ i, (Z i)ᴴ * Z i = 1 →
      ∀ X : Mat a, (∑ i, forward (input (Z i) X) C).trace = X.trace := by
  classical
  rw [normal_iff]
  have he {κ : Type} [Fintype κ] (Z : κ → Mat n) (X : Mat a) :
      (∑ i, forward (input (Z i) X) C).trace =
      ((∑ i, read (Z i) (traceOut C)) * X).trace := by
    rw [Matrix.sum_mul,trace_sum,trace_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← factor_forward hp,response_trace,key_action,factor_effect hp]
  constructor
  · intro h κ _ Z hz X
    rw [he,h Z hz,Matrix.one_mul]
  intro h κ _ Z hz
  ext x y
  have hx := h Z hz (Matrix.single y x 1)
  rw [he] at hx
  have hi : ((1:Mat a) * Matrix.single y x 1).trace = (Matrix.single y x (1:ℂ)).trace :=
      by rw [Matrix.one_mul]
  have heq := hx.trans hi.symm
  rw [trace_mul_single,trace_mul_single] at heq
  simpa using heq

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
