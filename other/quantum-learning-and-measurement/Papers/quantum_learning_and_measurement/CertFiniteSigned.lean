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

public import Papers.quantum_learning_and_measurement.CertFiniteDiscard

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-outcome sign observable on an arbitrary register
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

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

/-- `swapPair` is given by `Matrix.single a b 1 + Matrix.single b a 1`. -/
def swapPair (a b : D) : Mat D :=
  Matrix.single a b 1 + Matrix.single b a 1

omit [Fintype D] in
theorem pair_selfadjoint (a b : D) : (swapPair a b).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [swapPair,add_comm]

theorem swap_cube {a b : D} (h : a ≠ b) :
    swapPair a b * swapPair a b * swapPair a b = swapPair a b := by
  simp only [swapPair,Matrix.add_mul,Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ h,Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    Matrix.single_mul_single_same,one_mul,zero_add,add_zero]

theorem cubic_positive (ha : A.IsHermitian) (hc : A * A * A = A) :
    (1-A).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (1-A*A)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,ha.eq,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc (A*A),hc,sub_self,
        sub_zero] at hh
  have hz := hh.add (posSemidef_conjTranspose_mul_self (1-A))
  rw [conjTranspose_sub,conjTranspose_one,ha.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one] at hz
  have he : 1-A*A + (1-A-(A-A*A)) = (2:ℂ) • (1-A) := by rw [two_smul]; abel
  rw [he] at hz
  have hp := hz.smul (show (0:ℂ) ≤ (2:ℂ)⁻¹ by positivity)
  rwa [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hp

/-- `minusEffect` is given by `(2:ℂ)⁻¹ • (1-swapPair a b)`. -/
def minusEffect (a b : D) := (2:ℂ)⁻¹ • (1-swapPair a b)

omit [Fintype D] in
theorem sign_effect [Finite D] {a b : D} (h : a ≠ b) :
    (minusEffect a b).PosSemidef ∧ (1-minusEffect a b).PosSemidef := by
  let _ := Fintype.ofFinite D
  have hh := pair_selfadjoint a b
  have he := swap_cube h
  refine ⟨(cubic_positive hh he).smul (by positivity),?_⟩
  have ht : -swapPair a b * -swapPair a b * -swapPair a b = -swapPair a b := by
    rw [neg_mul_neg,mul_neg,he]
  have hi : 1 - minusEffect a b = (2:ℂ)⁻¹ • (1- -swapPair a b) := by
    rw [minusEffect,sub_eq_iff_eq_add,← smul_add,sub_neg_eq_add]
    rw [show 1+swapPair a b + (1-swapPair a b) = (2:ℂ) • (1:Mat D) by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [hi]
  exact (cubic_positive hh.neg ht).smul (by positivity)

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
