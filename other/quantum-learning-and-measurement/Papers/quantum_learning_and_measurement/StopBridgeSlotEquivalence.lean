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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotMemory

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

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

variable {Q : ι → Matrix (B × A) (Slots m D) ℂ}

omit [DecidableEq ι] in
omit [DecidableEq B] in
theorem test_iff (Q : ι → Matrix (B × A) (Slots m D) ℂ) :
    ChannelTest (memory Q) ↔ Experiment (applyK Q) := by
  classical
  constructor
  · intro h
    refine ⟨applyK_complete _,fun C hc => (valid_iff _).mpr ⟨?_,?_⟩⟩
    · exact (applyK_complete Q).matrix (tensor_psd C fun i => (hc i).1)
    apply channel_quadratic_ext
    intro x hx
    have ht := (h x hx).normalized C hc
    rw [Fintype.sum_unique,marginal_slice] at ht
    rw [ht,Matrix.one_mulVec,dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hx]
    simp
  intro h x hx
  refine ⟨fun _ => Matrix.posSemidef_conjTranspose_mul_self _,fun C hc => ?_⟩
  rw [Fintype.sum_unique,marginal_slice,((valid_iff _).mp (h.normalized C hc)).2,
    Matrix.one_mulVec,dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K,hx]
  simp

omit [DecidableEq ι] [DecidableEq A] [Fintype A] [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem memory_output (Q : ι → Matrix (B × A) (Slots m D) ℂ) (V : Mat D) :
    Radius.output (memory Q) V = original (applyK Q) V := by
  rw [Radius.output,reduced,operator,original,applyK_eval,product_outer]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  rfl

omit [DecidableEq B] in
theorem Experiment.as_test (hf : Experiment F) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Matrix (B × ι) (Slots m D × A) ℂ),
      ChannelTest K ∧ Radius.output K = original F := by
  classical
  obtain ⟨Q,rfl⟩ := kraus hf.complete.positive
  exact ⟨_,inferInstance,memory Q,(test_iff Q).mpr hf,funext (memory_output Q)⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
