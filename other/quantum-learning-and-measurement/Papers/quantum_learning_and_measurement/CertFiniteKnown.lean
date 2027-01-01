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

public import Papers.quantum_learning_and_measurement.CertFiniteRotate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalence of the identity problem and the known target problem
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

variable {C : Mat (D × D)} {ε : ℝ} {t : ℕ}

variable {U : Mat D}

theorem known_target (hc : Channel C) (hu : Uᴴ * U = 1) :
    Channel (channelTarget Uᴴ C) ∧
    (channelTarget Uᴴ C = choiOp 1 ↔ C = choiOp U) ∧
    echoHalfDiamond (channelTarget Uᴴ C) (choiOp 1) = echoHalfDiamond C (choiOp U) := by
  have hv : (Uᴴ)ᴴ*Uᴴ=1 := by rw [conjTranspose_conjTranspose];exact mul_eq_one_comm.mp hu
  have he : channelTarget Uᴴ (choiOp U) = choiOp 1 := by rw [compose_single,hu]
  refine ⟨post_channel hc hv,⟨fun h => ?_,fun h => by rw [h,he]⟩,?_⟩
  · have hh := congrArg (channelTarget (r:=D) U) h
    rw [← channelTarget_compose,mul_eq_one_comm.mp hu,target_identity,compose_single,
      Matrix.mul_one] at hh
    exact hh
  · rw [← he,post_distance hc (unitary_channel U hu) hv]

theorem known_converse (hc : Channel C) (hu : Uᴴ * U = 1) :
    Channel (channelTarget U C) ∧
      channelTarget U (choiOp 1) = choiOp U ∧
      echoHalfDiamond (channelTarget U C) (choiOp U) = echoHalfDiamond C (choiOp 1) := by
  have h := post_distance hc (ideal_bell D) hu
  rw [compose_single U 1,Matrix.mul_one] at h
  exact ⟨post_channel hc hu,by rw [compose_single,Matrix.mul_one],h⟩

theorem reduce (hu : Uᴴ * U = 1) {v : ℝ} {n k L : ℕ} {S : ℝ}
    (h : Performance D n L k S ε v) :
    ∃ P, Laboratory D n L k S P ∧ P (channelTarget Uᴴ (choiOp U)) = 1 ∧
      ∀ C : Mat (D × D), Channel C → ε ≤ echoHalfDiamond C (choiOp U) →
        P (channelTarget Uᴴ C) ≤ Real.exp (-v) := by
  obtain ⟨P,hp,he,hv⟩ := h
  refine ⟨P,hp,by rw [compose_single,hu,he],fun C hc ha => ?_⟩
  obtain ⟨ht,_,hh⟩ := known_target hc hu
  exact hv _ ht (ha.trans_eq hh.symm)

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
