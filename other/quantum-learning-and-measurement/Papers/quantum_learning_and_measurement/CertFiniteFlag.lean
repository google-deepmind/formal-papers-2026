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

public import Papers.quantum_learning_and_measurement.CertFiniteDecoder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Encoding a reference and a signal with a flag bypassing the channel
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

/-- Abbreviation for `Unit ⊕ J`. -/
abbrev Lab (J : Type) := Unit ⊕ J
/-- Abbreviation for `D ⊕ D`. -/
abbrev Aux (D : Type) := D ⊕ D

/-- `input` is given by `Matrix.of fun i _ => r i`. -/
def input (r : Ket D) : Col D := Matrix.of fun i _ => r i

/-- `encode` is given by `fromBlocks (input r) 0 0 V`. -/
def encode (r : Ket D) (V : Matrix D J ℂ) : Matrix (Aux D) (Lab J) ℂ :=
  fromBlocks (input r) 0 0 V

/-- `flagged` is given by `fromBlocks A 0 0 A`. -/
def flagged (A : Mat D) : Mat (Aux D) := fromBlocks A 0 0 A

omit [DecidableEq D] in
theorem input_element (r : Ket D) (A : Mat D) :
    ((input r)ᴴ * (A * input r)) () () = ⟪r,act A r⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  simp only [Matrix.mul_apply,input,of_apply,Matrix.conjTranspose_apply,act,
    WithLp.ofLp_toLp,dotProduct,Matrix.mulVec,Pi.star_apply]

omit [DecidableEq D] in
theorem input_unit (hr : ‖r‖ = 1) : (input r)ᴴ * input r = 1 := by
  have he : star r.ofLp ⬝ᵥ r.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hr,RCLike.ofReal_one,one_pow]
  ext i j : 1
  rw [Subsingleton.elim i j,Matrix.one_apply_eq]
  exact he

omit [DecidableEq D] [Fintype J] in
theorem encode_unit (hr : ‖r‖ = 1) (hv : Vᴴ * V = 1) :
    (encode r V)ᴴ*encode r V = 1 := by
  simp only [encode,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,hv,input_unit hr,fromBlocks_one]

theorem flag_family (hk : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (flagged (K i))ᴴ*flagged (K i) = 1 := by
  have h : ∑ i, (flagged (K i))ᴴ*flagged (K i) = flagged (∑ i,(K i)ᴴ * K i) := by
    simp only [flagged,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
    ext (a|a) (b|b) : 1 <;> simp [Matrix.sum_apply]
  rw [h,hk,flagged,fromBlocks_one]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
