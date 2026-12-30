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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPathEnergy
public import Papers.quantum_learning_and_measurement.LearnBridgeGaussian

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

/-- `stageOp` is given by `⟨ι,inferInstance,B⟩`. -/
def stageOp (B : ι → Matrix b a ℂ) : StopBridge.Operation a b :=
  ⟨ι,inferInstance,B⟩

omit [DecidableEq b] [Fintype b] [DecidableEq a] [Fintype a] in
theorem output_dual (B : ι → Matrix b a ℂ) : output B = (dualChoi (stageOp B))ᵀ := by
  ext i j
  rw [Matrix.transpose_apply,dualChoi_apply,output,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [outer_apply,mul_comm]; rfl

omit [DecidableEq b] [Fintype b] [DecidableEq a] [Fintype a] in
theorem output_positive (B : ι → Matrix b a ℂ) : (output B).PosSemidef := by
  rw [output_dual]
  exact (dualChoi_pos _).transpose

omit [DecidableEq a] [DecidableEq b] in
theorem output_trace (B : ι → Matrix b a ℂ) :
    (output B).trace = (∑ i, (B i)ᴴ * B i).trace := by
  classical
  rw [output_dual,trace_transpose,← foldTrace,dualChoi_fold]
  simp only [StopBridge.Operation.pull,Matrix.mul_one]
  rfl

omit [DecidableEq a] in
theorem trace_real {X Y : Mat a} (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have ht := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rwa [trace_sub,Complex.sub_re,sub_nonneg] at ht

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
