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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputAction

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

omit [DecidableEq a] [Fintype a] in
theorem units_mass (n : Type) [Fintype n] [DecidableEq n] :
    ∑ u : n × n, (unitWire u)ᴴ * unitWire u = (Fintype.card n : ℂ) • (1 : Mat n) := by
  rw [Fintype.sum_prod_type]
  ext x y
  by_cases he : x = y <;>
    simp [Matrix.sum_apply,unitWire,Matrix.single_apply,ite_and,he]

theorem units_read (G : Mat (Entry n a)) (u : n × n) (x y : a) :
    read (unitWire u) G x y = G (u.1,u.2,x) (u.1,u.2,y) := by
  simp [read,channelEmbed,Matrix.mul_apply,unitWire,Matrix.single_apply,ite_and,
    Fintype.sum_prod_type]

theorem Normal.trace {G : Mat (Entry n a)} (hg : Normal G) :
    G.trace = (Fintype.card n : ℂ) * Fintype.card a := by
  have h := hg unitWire _ (units_mass n)
  have ht := congrArg Matrix.trace h
  rw [trace_sum,trace_smul,trace_one,smul_eq_mul] at ht
  rw [← ht]
  simp only [Matrix.trace,diag_apply,units_read,Fintype.sum_prod_type]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
