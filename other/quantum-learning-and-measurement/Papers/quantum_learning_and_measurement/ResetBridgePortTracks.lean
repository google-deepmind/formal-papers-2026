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

public import Papers.quantum_learning_and_measurement.ResetBridgePortState

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

/-- Fields of `Tracks` for the companion construction: `source`, `target`, `initial`, `disjoint`.
-/
structure Tracks (A B U : Mat n) : Prop where
  /-- `Tracks.source` has type `Uᴴ * U = A`. -/
  source : Uᴴ * U = A
  /-- `Tracks.target` has type `U * Uᴴ = B`. -/
  target : U * Uᴴ = B
  /-- `Tracks.initial` has type `U * A = U`. -/
  initial : U * A = U
  /-- `Tracks.disjoint` has type `U * B = 0`. -/
  disjoint : U * B = 0

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.left (h : Tracks A B U) : A.PosSemidef :=
  h.source ▸ posSemidef_conjTranspose_mul_self U

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.right (h : Tracks A B U) : B.PosSemidef :=
  h.target ▸ posSemidef_self_mul_conjTranspose U

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.final (h : Tracks A B U) : B * U = U := by
  rw [← h.target,Matrix.mul_assoc,h.source,h.initial]

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.left_sq (h : Tracks A B U) : A * A = A := by
  calc
    _ = Uᴴ * U * A := congrArg (·*A) h.source.symm
    _ = _ := by rw [Matrix.mul_assoc,h.initial,h.source]

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.right_sq (h : Tracks A B U) : B * B = B := by
  calc
    _ = B * (U * Uᴴ) := congrArg (B*·) h.target.symm
    _ = _ := by rw [← Matrix.mul_assoc,h.final,h.target]

omit [Nonempty n] [DecidableEq n] in
lemma Tracks.initial_star (h : Tracks A B U) : A * Uᴴ = Uᴴ := by
  simpa only [conjTranspose_mul,h.left.isHermitian.eq] using congrArg Matrix.conjTranspose h.initial

omit [Nonempty n] in
lemma Tracks.spare (h : Tracks A B U) : U * (1 - B) = U := by
  rw [Matrix.mul_sub,Matrix.mul_one,h.disjoint,sub_zero]

omit [Nonempty n] in
lemma Tracks.spare_star (h : Tracks A B U) : (1 - B) * Uᴴ = Uᴴ := by
  simpa only [conjTranspose_mul,conjTranspose_sub,h.right.isHermitian.eq,conjTranspose_one] using
    congrArg Matrix.conjTranspose h.spare

omit [Nonempty n] in
lemma Tracks.complement (h : Tracks A B U) : (1-B) * (1-B) = 1-B := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,h.right_sq,sub_self,sub_zero]

omit [Nonempty n] [DecidableEq n] in
theorem Tracks.carry (h : Tracks A B U) (O : Type) [Fintype O] [DecidableEq O] :
    Tracks (carry O A) (carry O B) (carry O U) := by
  constructor
  · rw [carry_adjoint,carry_mul,h.source]
  · rw [carry_adjoint,carry_mul,h.target]
  · rw [carry_mul,h.initial]
  · rw [carry_mul,h.disjoint,carry_zero]

omit [Nonempty n] in
theorem tracks_basis (h : i ≠ j) (n : Type) [Fintype n] [DecidableEq n] :
    Tracks (atom i i ⊗ₖ (1:Mat n)) (atom j j ⊗ₖ (1:Mat n)) (atom j i ⊗ₖ (1:Mat n)) := by
  constructor
  · rw [conjTranspose_kronecker,atom_star,conjTranspose_one,← mul_kronecker_mul,
      atom_mul,Matrix.one_mul]
  · rw [conjTranspose_kronecker,atom_star,conjTranspose_one,← mul_kronecker_mul,
      atom_mul,Matrix.one_mul]
  · rw [← mul_kronecker_mul,atom_mul,Matrix.one_mul]
  · rw [← mul_kronecker_mul,atom_zero _ _ _ _ h,zero_kronecker]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
