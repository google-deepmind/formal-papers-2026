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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotEquivalence
public import Papers.quantum_learning_and_measurement.StopBridgeStateUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

omit [DecidableEq D] [DecidableEq B] [DecidableEq ι] in
theorem stack_action (Q : ι → Matrix B (Slots m D) ℂ) (C : Mat (Slots m D)) :
    ((channelStack Q)ᴴ * channelStack Q * C).trace = (applyK Q C).trace := by
  rw [channelStack_gram,Matrix.sum_mul,Matrix.trace_sum,applyK_eval,Matrix.trace_sum]
  exact sum_congr rfl fun i _ => (Matrix.trace_mul_cycle (Q i) C (Q i)ᴴ).symm

omit [DecidableEq B] [DecidableEq ι] in
theorem state_test_iff (Q : ι → Matrix B (Slots m D) ℂ) :
    JointTester (fun _ : Unit => (channelStack Q)ᴴ * channelStack Q) ↔
      StateExperiment (applyK Q) := by
  constructor
  · intro h
    refine ⟨applyK_complete _,fun C hc => ?_⟩
    have hh := h.normalized C hc
    rw [Fintype.sum_unique,stack_action] at hh
    exact hh
  intro h
  refine ⟨fun _ => Matrix.posSemidef_conjTranspose_mul_self _,fun C hc => ?_⟩
  rw [Fintype.sum_unique,stack_action,h.mass C hc]

omit [DecidableEq ι] [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem stack_state (Q : ι → Matrix B (Slots m D) ℂ) (V : Mat D) :
    state (channelStack Q) V = original (applyK Q) V := by
  rw [state,original,applyK_eval,product_outer]
  ext i j
  rw [omitEnv_apply,Matrix.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  rfl

omit [DecidableEq B] in
theorem StateExperiment.as_test (hf : StateExperiment F) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Matrix (B × ι) (Slots m D) ℂ),
      JointTester (fun _ : Unit => Kᴴ * K) ∧ state K = original F := by
  classical
  obtain ⟨Q,rfl⟩ := kraus hf.complete.positive
  exact ⟨_,inferInstance,channelStack Q,(state_test_iff Q).mpr hf,funext (stack_state Q)⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
