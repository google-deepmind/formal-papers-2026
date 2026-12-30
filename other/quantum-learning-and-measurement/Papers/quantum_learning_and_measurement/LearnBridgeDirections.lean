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

public import Papers.quantum_learning_and_measurement.LearnBridgeRows
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-dimensional filters

A unit vector determines a physical binary effect. Changing just its
amplitude gives a multiplicative family with the prescribed determinant.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

/-- Abbreviation for `EuclideanSpace ℂ D`. -/
abbrev Vec (D : Type*) := EuclideanSpace ℂ D

variable {D : Type*} [Fintype D] [DecidableEq D] {v : Vec D} {Q : Mat D}

/-- `ray` is given by `replicateCol Unit v.ofLp * (replicateCol Unit v.ofLp)ᴴ`. -/
def ray (v : Vec D) : Mat D :=
  replicateCol Unit v.ofLp * (replicateCol Unit v.ofLp)ᴴ

omit [DecidableEq D] in
theorem dot_self (v : Vec D) : star v.ofLp ⬝ᵥ v.ofLp = (‖v‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

omit [Fintype D] [DecidableEq D] in
theorem ray_nonneg (v : Vec D) : 0 ≤ ray v := (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq D] in
theorem ray_projection (hv : ‖v‖ = 1) : IsStarProjection (ray v) := by
  have h : (replicateCol Unit v.ofLp)ᴴ * replicateCol Unit v.ofLp = 1 := by
    ext i j
    rw [conjTranspose_replicateCol, replicateRow_mul_replicateCol_apply, dot_self, hv]
    simp
  refine ⟨?_, (ray_nonneg v).isSelfAdjoint⟩
  unfold IsIdempotentElem ray
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (replicateCol _ _), h, Matrix.mul_one]

omit [DecidableEq D] in
theorem ray_trace (v : Vec D) : Matrix.trace (ray v) = (‖v‖ : ℂ) ^ 2 := by
  rw [ray, trace_mul_comm, conjTranspose_replicateCol]
  simp [Matrix.trace, dot_self]

/-- `turn` is given by `1 + (z - 1) • Q`. -/
def turn (Q : Mat D) (z : ℂ) := 1 + (z - 1) • Q

theorem turn_mul (hq : IsStarProjection Q) (z w : ℂ) :
    turn Q z * turn Q w = turn Q (z * w) := by
  unfold turn
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
    show Q * Q = Q from hq.isIdempotentElem, smul_smul, ← add_smul, add_assoc, ← add_smul]
  congr 2
  ring

theorem turn_star (hq : IsStarProjection Q) (z : ℂ) :
    star (turn Q z) = turn Q (star z) := by
  rw [turn, star_add, star_one, star_smul, hq.isSelfAdjoint.star_eq, star_sub,
    star_one, turn]

theorem turn_unitary (hq : IsStarProjection Q) {z : ℂ} (hz : Complex.normSq z = 1) :
    star (turn Q z) * turn Q z = 1 := by
  rw [turn_star hq, turn_mul hq, Complex.star_def, mul_comm, Complex.mul_conj, hz]
  simp [turn]

theorem turn_det (hv : ‖v‖ = 1) (z : ℂ) : (turn (ray v) z).det = z := by
  rw [turn, ray, conjTranspose_replicateCol, ← Matrix.smul_mul, ← replicateCol_smul,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dot_self, hv]
  simp

theorem turn_mass (Q X : Mat D) (a : ℝ) :
    mass (turn Q a) X = (Matrix.trace X).re + (a - 1) * mass Q X := by
  rw [turn, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.coe_smul, mass,
    add_mul, one_mul, trace_add, Complex.add_re, ← mass_smul]
  rfl


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
