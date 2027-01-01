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

public import Papers.quantum_learning_and_measurement.CertFiniteWing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Discarding the nonreturning components preserves the entire signal operator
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

omit [DecidableEq J] [Fintype D] in
theorem complement_encode (r : Ket D) (V : Matrix D J ℂ) :
    complement (encode r V) =
     fromBlocks (complement (input r)) 0 0 (complement V) := by
  simp only [encode,complement,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [← fromBlocks_one (l := D) (m := D)]
  ext (a|a) (b|b) : 1 <;> simp [Matrix.one_apply]

theorem decode_wing (o : Aux D → Lab J) (r : Ket D) (V : Matrix D J ℂ)
    (Z : Mat D) :
    channelMap (decoder o (encode r V)) (wing Z) =
      wing (Vᴴ * Z * input r) := by
  have he (i : Aux D) :
      (complement (encode r V) * wing Z * (complement (encode r V))ᴴ) i i = 0 := by
    rw [complement_encode,wing_map,wing_diag]
  rw [channelMap,Fintype.sum_option]
  have hz (i : Aux D) :
      decoder o (encode r V) (some i) * wing Z * (decoder o (encode r V) (some i))ᴴ = 0 :=
    zero_on_reset _ _ _ (he i)
  simp only [hz,Finset.sum_const_zero,add_zero]
  rw [decoder,encode,fromBlocks_conjTranspose,conjTranspose_zero,conjTranspose_zero,wing_map,
      conjTranspose_conjTranspose]

theorem oneCall_wing (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (Z : Col J) :
    oneCall K r V o (wing Z) = wing ((Vᴴ * certAmplitude K 1 r * V) * Z) := by
  have he := column_law K r V o (wing Z)
  have hz : ∃ Z' : Col J, oneCall K r V o (wing Z) = wing Z' := by
    have ha (X : Mat D) : channelMap (fun i => flagged (K i)) (wing X) =
        wing (∑ j, K j * X * (K j)ᴴ) := by
      simp only [channelMap,flagged,wing_map,wing_sum]
    rw [oneCall,encode,wing_map,ha]
    rw [← show encode r V = fromBlocks (input r) 0 0 V from rfl,decode_wing]
    exact ⟨_,rfl⟩
  obtain ⟨Z',hz⟩ := hz
  rw [hz] at he ⊢
  exact congrArg wing he

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
