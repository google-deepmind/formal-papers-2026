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

public import Papers.quantum_learning_and_measurement.StopBridgeOverlap
public import Papers.quantum_learning_and_measurement.UnitAmpChoi

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

/-- `ketBra` is given by `vecMulVec x.ofLp (star y.ofLp)`. -/
def ketBra (x y : Ket D) : Mat D := vecMulVec x.ofLp (star y.ofLp)

omit [Fintype D] [DecidableEq D] in
theorem ketBra_adj (x y : Ket D) : (ketBra x y)ᴴ = ketBra y x := by
  rw [ketBra,conjTranspose_vecMulVec,star_star]
  rfl

omit [DecidableEq D] in
theorem ketBra_square {x : Ket D} (hx : ‖x‖ = 1) (y : Ket D) :
    (ketBra x y)ᴴ * ketBra x y = outerKet y := by
  rw [ketBra_adj,ketBra,ketBra,vecMulVec_mul_vecMulVec,dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hx]
  simp [outerKet]

omit [DecidableEq D] in
theorem outer_projector {y : Ket D} (hy : ‖y‖ = 1) :
    outerKet y * outerKet y = outerKet y := by
  have h := ketBra_square hy y
  rwa [ketBra_adj] at h

theorem ketBra_contract {x y : Ket D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (ketBra x y)ᴴ * ketBra x y ≤ 1 := by
  have hp : IsStarProjection (outerKet y) :=
    ⟨outer_projector hy,(outer_positive _).isHermitian.star_eq⟩
  rw [ketBra_square hx]
  exact sub_nonneg.mp hp.one_sub_nonneg

omit [DecidableEq D] in
theorem ketBra_pair (x y u v : Ket D) :
    (ketBra x y * ketBra u v).trace = ⟪y,u⟫_ℂ * ⟪v,x⟫_ℂ := by
  rw [ketBra,ketBra,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (star y.ofLp),EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]

omit [DecidableEq D] in
theorem ketBra_apply (K : Mat D) (x y : Ket D) :
    K * ketBra x y * Kᴴ = ketBra (act K x) (act K y) := by
  rw [ketBra,mul_vecMulVec,vecMulVec_mul,← star_mulVec]
  rfl

omit [DecidableEq D] [DecidableEq κ] in
theorem apply_sum (K : κ → Mat D) (x : Ket D) :
    act (∑ j, K j) x = ∑ j, act (K j) x := by
  simp only [act,Matrix.sum_mulVec,WithLp.toLp_sum]

omit [DecidableEq D] [DecidableEq κ] in
theorem coherence (K : κ → Mat D) (U : Mat D) (v r : Ket D) :
    (ketBra (act U r) (act U v) * unitAmpApply (∑ j, choiOp (K j)) (ketBra v r)).trace =
      ⟪act U v,act (certAmplitude K U r) v⟫_ℂ := by
  rw [unitAmpApply_kraus,Matrix.mul_sum,Matrix.trace_sum,certAmplitude,apply_sum,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [ketBra_apply,ketBra_pair,act_smul,inner_smul_right,certOverlap,inner_conj_symm,mul_comm]

theorem perfect_coherence {U : Mat D} (hu : Uᴴ * U = 1) {v r : Ket D}
    (hv : ‖v‖ = 1) (hr : ‖r‖ = 1) :
    (ketBra (act U r) (act U v) * unitAmpApply (choiOp U) (ketBra v r)).trace = 1 := by
  rw [unitAmpApply_choi,ketBra_apply,ketBra_pair,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,unitary_norm hu hv,unitary_norm hu hr]
  simp

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
