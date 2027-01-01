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

public import Papers.quantum_learning_and_measurement.CertFiniteSingle
public import Papers.quantum_learning_and_measurement.EchoChannelReplacement
public import Papers.quantum_learning_and_measurement.EchoChannelCap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Postcomposition with the known target inverse in Choi coordinates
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

theorem send_identity (C : Mat (D × D)) :
    echoAmplified C (choiOp 1) = C := by
  ext i j
  simp [echoAmplified,choiOp,choiKet,Matrix.vecMulVec_apply,Matrix.one_apply]

theorem target_identity (X : Mat (D × D)) : channelTarget (1:Mat D) X = X := by
  rw [channelTarget,tail_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem compose_single (U A : Mat D) :
    channelTarget U (choiOp A) = choiOp (U*A) := by
  have he := channelTarget_compose U A (choiOp (1:Mat D))
  rw [← cert_choi_apply,← cert_choi_apply A,send_identity,send_identity] at he
  exact he.symm

theorem compose_sum (U : Mat D) (Z : κ → Mat (D × D)) :
    channelTarget U (∑ j, Z j) = ∑ j, channelTarget U (Z j) := by
  rw [channelTarget,Matrix.mul_sum,Matrix.sum_mul]
  rfl

theorem compose_choi (U : Mat D) (K : κ → Mat D) :
    channelTarget U (∑ j, choiOp (K j)) = ∑ j, choiOp (U*K j) := by
  simp only [compose_sum,compose_single]

theorem compose_eval (hc : Channel C) (U : Mat D) (X : Mat (D × D)) :
    echoAmplified (channelTarget U C) X = channelTarget U (echoAmplified C X) := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  rw [compose_choi,cert_choi_amplify,cert_choi_amplify]
  change (∑ j, channelTarget (U*K j) X) = channelTarget U (∑ j, channelTarget (K j) X)
  simp only [channelTarget_compose,compose_sum]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
