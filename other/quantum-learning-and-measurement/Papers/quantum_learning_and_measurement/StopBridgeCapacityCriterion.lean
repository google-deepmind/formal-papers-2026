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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityMeasure
public import Papers.quantum_learning_and_measurement.StopBridgeSlotMachine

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
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
theorem normalized_of_transpose
    (h : Slot.Preserves (Slot.applyK (wires C))) : Normalized C := by
  intro K hk X
  refine Matrix.induction_on' X ?_ ?_ ?_
  · simp
  · intro X Y hX hY
    rw [Matrix.kronecker_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,hX,hY]
  intro a b z
  rw [show Matrix.single a b z = z • (Matrix.single a b 1 : Mat A) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]]
  rw [kronecker_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    trace_unit,h K hk]
  congr 1
  conv_rhs => rw [← Matrix.one_mul (Matrix.single a b (1:ℂ)),Matrix.trace_mul_comm,
    Matrix.trace_single_mul,one_smul]

theorem criterion :
    Normalized C ↔ Slot.Preserves (Slot.applyK (wires C)) :=
  ⟨Normalized.preserves,normalized_of_transpose⟩

/-- `circuit` is given by `one (Matrix.of fun b j => S.wire i (b,j.2) j.1)`. -/
def circuit (S : Simulator D A B) (i : S.κ) : Operation (Entry D A) B :=
  one (Matrix.of fun b j => S.wire i (b,j.2) j.1)

omit [Fintype A] [DecidableEq B] in
theorem circuit_map (S : Simulator D A B) :
    Slot.applyK (wires (circuit S)) = S.transform := by
  ext X a b
  rw [Slot.applyK_eval]
  change (∑ z : Σ _ : S.κ, Unit, S.wire z.1 * X * (S.wire z.1)ᴴ) a b = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_unique]
  rfl

theorem circuit_valid (S : Simulator D A B) : Normalized (circuit S) := by
  rw [criterion,circuit_map]
  exact Slot.machine_preserves _

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
