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

public import Papers.quantum_learning_and_measurement.CertFiniteIterate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One measured amplitude as a linear function of the device Choi operator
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

/-- `deviceMatrix` is given by `Matrix.of fun a b => ∑ i, ∑ j, r i * conj (r j) * C (a,b) (i,j)`.
-/
def deviceMatrix (C : Mat (D × D)) (r : Ket D) : Mat D :=
  Matrix.of fun a b => ∑ i, ∑ j, r i * conj (r j) * C (a,b) (i,j)

theorem amplitude_entry (A : Mat D) (r : Ket D) (a b : D) :
    deviceMatrix (choiOp A) r a b = conj ⟪act (1:Mat D) r, act A r⟫_ℂ * A a b := by
  rw [show act 1 r = r by simp [act],EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  simp only [deviceMatrix,Matrix.of_apply,choiOp,Matrix.vecMulVec_apply,choiKet,
    act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,
    map_sum,map_mul,starRingEnd_self_apply,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem amplitude_matrix (K : κ → Mat D) (r : Ket D) :
    deviceMatrix (∑ i, choiOp (K i)) r = certAmplitude K 1 r := by
  ext a b : 1
  rw [certAmplitude,Matrix.sum_apply]
  simp only [certOverlap,Matrix.smul_apply,smul_eq_mul,← amplitude_entry,
    deviceMatrix,of_apply,Matrix.sum_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem amplitude_target (hr : ‖r‖ = 1) : deviceMatrix (choiOp 1) r = 1 := by
  ext a b : 1
  rw [amplitude_entry,show act 1 r = r by simp [act],inner_self_eq_norm_sq_to_K,hr,
    RCLike.ofReal_one,one_pow,map_one,one_mul]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
