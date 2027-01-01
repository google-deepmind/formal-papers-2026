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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCarry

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

/-- `conform` is given by `action (factor (dualChoi (stageOp (wire L)))).op`. -/
def conform (L : Action n a b ι) : Action n a b (Branch n a b) :=
  action (factor (dualChoi (stageOp (wire L)))).op

theorem conform_key (L : Action n a b ι) : key (conform L) = key L := by
  let R := stageOp (wire L)
  have hr : (dualChoi R).PosSemidef := dualChoi_pos _
  refine (key_action (factor (dualChoi R))).trans ?_
  rw [factor_effect hr,dualChoi_fold]
  exact (key_action R).symm.trans (congrArg key (action_wire _))

theorem conform_map (L : Action n a b ι) (V : Mat n) (X : Mat a) :
    channelMap (fun i => conform L i V) X = channelMap (fun i => L i V) X := by
  let R := stageOp (wire L)
  have hr : (dualChoi R).PosSemidef := dualChoi_pos _
  refine (action_map (factor (dualChoi R)) V X).trans ?_
  rw [factor_forward hr,forward_identity,← action_map]
  change channelMap (fun i => action (wire L) i V) X = _
  rw [action_wire]

omit [Fintype b] [DecidableEq b] in
theorem conform_link (L : Action n a d ι) (V : Mat n) (T : Mat (b × d)) :
    link (conform L) V T = link L V T := by
  have he : Radius.Slot.applyK (fun i => conform L i V) =
      Radius.Slot.applyK (fun i => L i V) := LinearMap.ext (conform_map L V)
  rw [link,link,he]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
