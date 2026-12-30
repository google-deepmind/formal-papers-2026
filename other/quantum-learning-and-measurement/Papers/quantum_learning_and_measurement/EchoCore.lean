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

public import Papers.quantum_learning_and_measurement.EchoFactor
public import Papers.quantum_learning_and_measurement.EchoMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent one-query representation

For a positive call count and a fixed nominal unitary, choose one
purification of the averaged slot density. One linear contraction then
reproduces the averaged insertion for every complex matrix at once.
The equalities are equalities of vectors and operators with their phase
intact, even when the input density has a kernel.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n h : Type} [Fintype n] [DecidableEq n] [Fintype h] {m : ℕ}
  {K : Matrix h (Slots m n) ℂ} {U V B : Mat n} {C : Matrix h (n × n) ℂ}

lemma echo_probe_action (B X : Mat n) :
    act (carry n Bᵀ) (WithLp.toLp 2 (choiKet X)) = pureKet B X := by
  ext ⟨i,j⟩
  simp [act, carry, pureKet, pureVec, choiKet, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply, mul_comm]

lemma echo_probe_gram (B : Mat n) :
    (carry n Bᵀ)ᴴ * carry n Bᵀ = carry n (B * Bᴴ)ᵀ := by
  rw [carry_adjoint, carry_mul, conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.transpose_mul]

/-- A common simulator for the whole complex insertion space. -/
structure Echo (K : Matrix h (Slots m n) ℂ) (U B : Mat n)
    (C : Matrix h (n × n) ℂ) : Prop where
  /-- `Echo.unit` has type `‖pureVec B‖ = 1`. -/
  unit : ‖pureVec B‖ = 1
  /-- `Echo.defect` has type `(1 - Cᴴ * C).PosSemidef`. -/
  defect : (1 - Cᴴ * C).PosSemidef
  /-- `Echo.contract` has type `∀ x, ‖act C x‖ ≤ ‖x‖`. -/
  contract : ∀ x, ‖act C x‖ ≤ ‖x‖
  /-- `Echo.operator` has type `C * carry n Bᵀ = echoMean K U`. -/
  operator : C * carry n Bᵀ = echoMean K U
  /-- `Echo.identity` has type `∀ X, act C (pureKet B X) = echoInsert K U X`. -/
  identity : ∀ X, act C (pureKet B X) = echoInsert K U X
  /-- `Echo.nominal` has type `act C (pureKet B U) = echoState K U`. -/
  nominal : act C (pureKet B U) = echoState K U
  /-- `Echo.output` has type `∀ V, Vᴴ * V = 1 → ‖echoState K V‖ = 1`. -/
  output : ∀ V, Vᴴ * V = 1 → ‖echoState K V‖ = 1

theorem Echo.trace_bound (he : Echo K U B C) (X : Mat n) :
    ‖echoInsert K U X‖ ^ 2 ≤ (B * Bᴴ * Xᴴ * X).trace.re := by
  rw [← he.identity, ← pureKet_inner, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (he.contract _) _

theorem Echo.probe_unit (he : Echo K U B C) (hv : Vᴴ * V = 1) : ‖pureKet B V‖ = 1 := by
  apply pureKet_unit rfl _ hv
  rw [Matrix.trace_mul_comm, ← pureVec_inner, inner_self_eq_norm_sq_to_K, he.unit,
    RCLike.ofReal_one, one_pow]

theorem echo_exists (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) :
    ∃ (ρ B : Mat n) (C : Matrix h (n × n) ℂ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ B * Bᴴ = ρ ∧ Echo K U B C := by
  obtain ⟨ρ,hp,htr,hg⟩ := echo_density hm ht hu
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
  rw [star_eq_conjTranspose] at hb
  rw [hb, ← echo_probe_gram] at hg
  obtain ⟨C,hc,hop⟩ := echo_factor _ _ hg
  have hi (X : Mat n) : act C (pureKet B X) = echoInsert K U X := by
    rw [← echo_probe_action, ← act_mul, hop]
    rfl
  exact ⟨ρ,B,C,hp,htr,hb.symm,pureVec_unit hb.symm htr,hc,echo_contract hc,hop,hi,
    (hi U).trans (echoInsert_nominal hm K U),fun _ hv => echoState_unit ht hv⟩


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
