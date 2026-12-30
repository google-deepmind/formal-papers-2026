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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityControlled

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
variable {H : Type} [Fintype H] {r t s : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {X : H → Params r → Direction t → ℂ}
variable {Y : H → Params r → Direction 0 → ℂ}

theorem survival_report (Y : H → Params r → Direction 0 → ℂ) :
    report (fun j θ => state (WithLp.toLp 2 (Y j θ))) =
      (fun a θ => survivalLaw Y θ a) := by
  have hn (a θ) : ‖(WithLp.toLp 2 (Y a θ) : Cells 0)‖^2 = ‖Y a θ none‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl
  funext a θ
  cases a <;> simp only [report,Option.elim,state_trace,hn,survivalLaw]

theorem controlled_physical (hw : Wᴴ * W = 1) (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (hy : Controlled (controlledGate W f) (ks ++ [k]) Y) :
    Physical f ks (fun a θ => survivalLaw Y θ a) := by
  rw [← survival_report]
  refine History.observe (k:=k) ?_ hu
  intro Ω _ b
  exact controlled_history hw hu hy b

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
