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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPacking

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

/-- `carry` in the companion construction. -/
def carry (L : Action n a d ι) (U : Matrix h d ℂ) : Action n a h ι := fun i =>
  { toFun := fun V => U * L i V
    map_add' := by intro V Z; rw [map_add,Matrix.mul_add]
    map_smul' := by intro c V; rw [map_smul,Matrix.mul_smul]; rfl }

omit [Fintype n] [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h] [Fintype ι]
  [DecidableEq d] in
theorem wire_carry (L : Action n a d ι) (U : Matrix h d ℂ) (i : ι) :
    wire (carry L U) i = U * wire L i := rfl

omit [Fintype n] [Fintype a] [DecidableEq a] [DecidableEq h] in
theorem carry_key (L : Action n a d ι) {U : Matrix h d ℂ} (hu : Uᴴ * U = 1) :
    key (carry L U) = key L := by
  rw [key,key]
  exact Finset.sum_congr rfl fun i _ => by
    rw [wire_carry,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]

omit [DecidableEq d] [DecidableEq h] [DecidableEq a] [Fintype h] [DecidableEq n]
  [Fintype n] in
theorem carry_map (L : Action n a d ι) (U : Matrix h d ℂ) (V : Mat n) (X : Mat a) :
    channelMap (fun i => carry L U i V) X =
      U * channelMap (fun i => L i V) X * Uᴴ := by
  simp only [channelMap,Matrix.mul_sum,Matrix.sum_mul,carry,LinearMap.coe_mk,AddHom.coe_mk,
    conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
