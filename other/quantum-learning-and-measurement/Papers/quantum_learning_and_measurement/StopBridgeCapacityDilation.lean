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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityChoi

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
variable {C : ι → Operation (Entry D A) B}
omit [DecidableEq D] in
theorem trace_unit (C : ι → Operation (Entry D A) B) (K : Mat (D × D)) (a b : A) :
    (effect C * (K ⊗ₖ (Matrix.single a b 1))).trace =
    Slot.marginal B A (Slot.applyK (wires C) K) b a := by
  classical
  refine Matrix.induction_on' K ?_ ?_ ?_
  · simp
  · intro K J hk hj
    rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.trace_add,hk,hj,map_add,map_add,Matrix.add_apply]
  intro i j z
  have he : Matrix.single i j z = z • (Matrix.single i j 1 : Mat (D × D)) := by
    ext a b
    simp [Matrix.single_apply,mul_ite]
  rw [he,smul_kronecker,Matrix.mul_smul,Matrix.trace_smul,map_smul,map_smul,
    Matrix.smul_apply,Matrix.single_kronecker_single,one_mul,Matrix.trace_mul_comm,
    Matrix.trace_single_mul,one_smul,effect_entry,Slot.marginal_unit,Matrix.submatrix_apply]

theorem Normalized.preserves (h : Normalized C) :
    Slot.Preserves (Slot.applyK (wires C)) := by
  intro K hk
  ext a b
  rw [← trace_unit,h K hk,← Matrix.one_mul (Matrix.single b a (1:ℂ)),
    Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul]

theorem Normalized.dilation (h : Normalized C) :
    ∃ (r : ℕ) (L : Matrix (D × Fin r) A ℂ) (J : Matrix (B × Labels C) (D × Fin r) ℂ),
      r ≤ Fintype.card D * Fintype.card A ∧ Slot.Resolves (wires C) L J := by
  obtain ⟨r,L,J,hr,_,hh⟩ := Slot.dilation h.preserves
  exact ⟨r,L,J,hr,hh⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
