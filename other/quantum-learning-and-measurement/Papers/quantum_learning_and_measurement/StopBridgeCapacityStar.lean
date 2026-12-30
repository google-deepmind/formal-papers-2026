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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityTotal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {H : Type} [Fintype H] {Y : H → Params p → Direction 0 → ℂ}
theorem star_transfer (hy : Controlled (Star.test p) (ks ++ [0]) Y) :
    Physical (Star.U p) ks (fun a θ => ‖Y a θ none‖^2) := by
  let Z (a : H) (θ : Params p) := state (WithLp.toLp 2 (Y a θ))
  have he (a θ) : (Z a θ).trace.re = ‖Y a θ none‖^2 := by
    unfold Z
    rw [state_trace,EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl
  have hm (θ) : ∑ a, (Z a θ).trace.re = 1 := by
    have ht := (Star.to_schedule hy).track.mass θ
    simpa only [Z,state_trace] using ht
  have hp : Physical (Star.U p) ks (fun a θ => (Z a θ).trace.re) := by
    refine History.total (k:=0) ?_ (Star.sensor p).unitary hm
    intro Ω _ b
    exact controlled_history (Star.workspace_iso p) (Star.sensor p).unitary hy b
  simpa only [he] using hp

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
