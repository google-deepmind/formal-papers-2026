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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputUnitaryCut
public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRecovery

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
/-- Abbreviation for `b × Entry n a`. -/
abbrev Branch (n a b : Type) := b × Entry n a

/-- `action` in the companion construction. -/
def action (M : ι → Matrix b (Entry n a) ℂ) : Action n a b ι := fun i =>
  { toFun := fun V => M i * channelEmbed V
    map_add' := by
      intro V Z
      have h : channelEmbed (a := a) (V + Z) = channelEmbed V + channelEmbed Z := by
        ext u x
        by_cases hu : u.2.2 = x <;> simp [channelEmbed,hu]
      rw [h,Matrix.mul_add]
    map_smul' := by
      intro c V
      have h : channelEmbed (a := a) (c • V) = c • channelEmbed V := by
        ext u x
        simp [channelEmbed]
      rw [h,Matrix.mul_smul,RingHom.id_apply] }

omit [Fintype b] [DecidableEq b] [Fintype ι] in
theorem wire_action (M : ι → Matrix b (Entry n a) ℂ) (i : ι) :
    wire (action M) i = M i := by
  ext z u
  simp [wire,action,channelEmbed,unitWire,Matrix.single_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,ite_and]

omit [Fintype b] [DecidableEq b] [Fintype ι] in
theorem action_wire (L : Action n a b ι) : action (wire L) = L := by
  funext i
  exact LinearMap.ext (wire_apply L i)

theorem key_action (M : StopBridge.Operation (Entry n a) b) :
    key (action M.op) = M.pull 1 := by
  simp only [key,wire_action,StopBridge.Operation.pull,Matrix.mul_one]

/-- `input` is given by `channelEmbed V * X * (channelEmbed V)ᴴ`. -/
def input (V : Mat n) (X : Mat a) := channelEmbed V * X * (channelEmbed V)ᴴ

omit [DecidableEq b] [Fintype b] [DecidableEq n] in
theorem action_map (M : StopBridge.Operation (Entry n a) b) (V : Mat n) (X : Mat a) :
    channelMap (fun i => action M.op i V) X = M.push (input V X) := by
  simp [input,channelMap,action,StopBridge.Operation.push,Matrix.mul_assoc]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
