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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Signed matrix units and commuting specimen algebras

The index types `D` and `d` represent all ports of one specimen and the smaller
parameter register respectively. A unital star homomorphism for each site and
pairwise commutation express disjoint tensor factors. The ambient algebra need
not be given in any chosen tensor coordinates.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

/-- Square complex matrices with rows and columns indexed by d. -/
abbrev Mat (d : Type*) := Matrix d d ℂ

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]

/-- A signed copy of the matrix algebra. Multiplication of two signed entries
removes the sign. The unsigned copy can be supported on a proper subspace. -/
structure Split (D d : Type*) [Fintype D] [DecidableEq D] [Fintype d] [DecidableEq d] where
  /-- Linear map inserting the sign register along with the matrix. -/
  signed : Mat d →ₗ[ℂ] Mat D
  /-- Unsigned representation obtained after multiplying two signed entries. -/
  plain : Mat d →⋆ₙₐ[ℂ] Mat D
  /-- `Split.adjoint` has type `∀ B, star (signed B) = signed (star B)`. -/
  adjoint : ∀ B, star (signed B) = signed (star B)
  /-- `Split.pair` has type `∀ B C, signed B * signed C = plain (B * C)`. -/
  pair : ∀ B C, signed B * signed C = plain (B * C)
  /-- `Split.right` has type `∀ B C, signed B * plain C = signed (B * C)`. -/
  right : ∀ B C, signed B * plain C = signed (B * C)

/-- The two inverse weights. We use just the spectral bounds of a Choi matrix
between I/2 and 3I/2. -/
structure Model (D d : Type*) [Fintype D] [DecidableEq D] [Fintype d] [DecidableEq d]
    extends Split D d where
  /-- Self-adjoint weight whose squared norm is at most three halves. -/
  S : Mat D
  /-- Left inverse used to whiten each local insertion. -/
  L : Mat D
  /-- `Model.selfS` has type `IsSelfAdjoint S`. -/
  selfS : IsSelfAdjoint S
  /-- `Model.selfL` has type `IsSelfAdjoint L`. -/
  selfL : IsSelfAdjoint L
  /-- `Model.cancel` has type `L * S = 1`. -/
  cancel : L * S = 1
  /-- `Model.upper` has type `‖S‖ ^ 2 ≤ 3 / 2`. -/
  upper : ‖S‖ ^ 2 ≤ 3 / 2
  /-- `Model.lower` has type `‖L‖ ^ 2 ≤ 2`. -/
  lower : ‖L‖ ^ 2 ≤ 2

/-- Matrix representations whose images commute on distinct wires. -/
structure Wires (I D A : Type*) [Fintype D] [DecidableEq D] [CStarAlgebra A] where
  /-- Represent the local matrix on the specified wire. -/
  put : I → (Mat D →⋆ₐ[ℂ] A)
  /-- `Wires.disjoint` has type `∀ {i j : I}, i ≠ j → ∀ B C, Commute (put i B) (put j C)`. -/
  disjoint : ∀ {i j : I}, i ≠ j → ∀ B C, Commute (put i B) (put j C)

namespace Split

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Compression with an actual sign register. -/
def embed (J : Matrix D (C × d) ℂ) (Z : Mat C) : Mat d →ₗ[ℂ] Mat D where
  toFun B := J * (Z ⊗ₖ B) * Jᴴ
  map_add' B G := by rw [kronecker_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := by
    rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [DecidableEq D] in
theorem embed_mul (J : Matrix D (C × d) ℂ) (hJ : Jᴴ * J = 1)
    (Z Z' : Mat C) (B G : Mat d) :
    embed J Z B * embed J Z' G = embed J (Z * Z') (B * G) := by
  change J * _ * Jᴴ * (J * _ * Jᴴ) = J * _ * Jᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Jᴴ J,
    hJ, Matrix.mul_one, Matrix.mul_assoc J, ← mul_kronecker_mul]

omit [DecidableEq d] [Fintype D] [DecidableEq D] [DecidableEq C] in
theorem embed_star (J : Matrix D (C × d) ℂ) (Z : Mat C) (B : Mat d) :
    star (embed J Z B) = embed J (star Z) (star B) := by
  change star (J * _ * Jᴴ) = J * _ * Jᴴ
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, Matrix.mul_assoc]

/-- Construct the signed and plain copies from an isometry and a self-adjoint involution. -/
def ofIsometry (J : Matrix D (C × d) ℂ) (hJ : Jᴴ * J = 1)
    (Z : Mat C) (hz : IsSelfAdjoint Z) (hzz : Z * Z = 1) : Split D d where
  signed := embed J Z
  plain :=
    { toFun := embed J 1
      map_zero' := map_zero _
      map_add' := map_add _
      map_mul' := fun B G => by rw [embed_mul J hJ, one_mul]
      map_smul' := map_smul _
      map_star' := fun B => by rw [embed_star, star_one] }
  adjoint B := by rw [embed_star, hz.star_eq]
  pair B G := by
    change _ = embed J 1 _
    rw [embed_mul J hJ, hzz]
  right B G := by
    change _ * embed J 1 _ = _
    rw [embed_mul J hJ, mul_one]

theorem signed_norm (m : Split D d) (B : Mat d) : ‖m.signed B‖ ≤ ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, ← CStarRing.norm_star_mul_self,
    m.adjoint, m.pair, ← CStarRing.norm_star_mul_self]
  exact NonUnitalStarAlgHom.norm_apply_le m.plain _

end Split

namespace Model

variable (m : Model D d)

theorem cancel' : m.S * m.L = 1 := by
  simpa only [star_mul, m.selfS.star_eq, m.selfL.star_eq, star_one] using congrArg star m.cancel

/-- L M L for any local insertion. -/
def whiten : Mat D →ₗ[ℂ] Mat D where
  toFun B := m.L * B * m.L
  map_add' B G := by rw [mul_add, add_mul]
  map_smul' c B := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- The whitened tangent L 𝒜(B) L. -/
def tangent : Mat d →ₗ[ℂ] Mat D := m.whiten.comp m.signed

/-- Transfer of a test on the virtual register to the first specimen. -/
def transfer : Mat d →ₗ[ℂ] Mat D where
  toFun B := m.S * m.plain B * m.L
  map_add' B G := by rw [map_add, mul_add, add_mul]
  map_smul' c B := by rw [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem tangent_apply (B : Mat d) : m.tangent B = m.L * m.signed B * m.L := rfl

theorem transfer_apply (B : Mat d) : m.transfer B = m.S * m.plain B * m.L := rfl

theorem star_tangent (B : Mat d) : star (m.tangent B) = m.tangent (star B) := by
  rw [tangent_apply, tangent_apply, star_mul, star_mul, m.selfL.star_eq, m.adjoint, mul_assoc]

theorem right_action (B P : Mat d) : m.tangent B * m.transfer P = m.tangent (B * P) := by
  rw [tangent_apply, transfer_apply, tangent_apply, ← mul_assoc, ← mul_assoc,
    mul_assoc _ m.L m.S, m.cancel, mul_one, mul_assoc m.L, m.right]

theorem norm_tangent (B : Mat d) : ‖m.tangent B‖ ≤ 2 * ‖B‖ := by
  rw [tangent_apply]
  calc
    _ ≤ ‖m.L‖ * ‖B‖ * ‖m.L‖ := by
      apply (norm_mul_le _ _).trans
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (m.toSplit.signed_norm B) (norm_nonneg _))
    _ = ‖m.L‖ ^ 2 * ‖B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right m.lower (norm_nonneg _)

theorem norm_transfer_sq {P : Mat d} (hp : IsStarProjection P) : ‖m.transfer P‖ ^ 2 ≤ 3 := by
  rw [transfer_apply]
  calc
    _ ≤ (‖m.S‖ * 1 * ‖m.L‖) ^ 2 := by
      gcongr
      apply (norm_mul_le _ _).trans
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (hp.map m.plain).norm_le (norm_nonneg _))
    _ = ‖m.S‖ ^ 2 * ‖m.L‖ ^ 2 := by ring
    _ ≤ (3 / 2) * 2 := mul_le_mul m.upper m.lower (sq_nonneg _) (by norm_num)
    _ = 3 := by norm_num

end Model

/-- Matrix units on the virtual register. -/
def e (a b : d) : Mat d := single a b 1

omit [Fintype d] in
@[simp] theorem star_e (a b : d) : star (e a b) = e b a := by
  simp [e, star_eq_conjTranspose]

@[simp] theorem e_mul_e (a b c : d) : e a b * e b c = e a c := by
  simp [e, single_mul_single_same]

theorem e_mul_e_ne (a b c k : d) (h : b ≠ c) : e a b * e c k = 0 :=
  single_mul_single_of_ne _ _ _ _ h _

@[simp] theorem sum_e : ∑ a : d, e a a = 1 := sum_single_one

theorem e_mul_mul_e (a b c k : d) (U : Mat d) :
    e a b * U * e c k = U b c • e a k := by
  simp [e, single_mul_mul_single, smul_single]


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
