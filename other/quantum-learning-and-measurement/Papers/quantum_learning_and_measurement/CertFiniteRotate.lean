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

public import Papers.quantum_learning_and_measurement.CertFinitePost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unitary postcomposition preserves channels and their half diamond distance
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

open QuantumLearning.CombFactor (traceOut)

theorem channel_of_sum (hk : ∑ j, (K j)ᴴ * K j = 1) : Channel (∑ j, choiOp (K j)) := by
  refine ⟨Matrix.posSemidef_sum _ fun j _ => posSemidef_vecMulVec_self_star _, ?_⟩
  have he : traceOut (∑ j, choiOp (K j)) = (∑ j,(K j)ᴴ * K j)ᵀ := by
    ext i j : 1
    simp only [traceOut,Matrix.of_apply,Matrix.sum_apply,Matrix.transpose_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,choiOp,choiKet,vecMulVec,Pi.star_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [he,hk,transpose_one]

theorem post_channel (hc : Channel C) (hu : Uᴴ * U = 1) : Channel (channelTarget U C) := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  rw [compose_choi]
  apply channel_of_sum
  simpa only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul] using hk

theorem post_norm (hu : Uᴴ * U = 1) (X : Mat (D × D)) :
    traceNorm (channelTarget U X) = traceNorm X := by
  have hl := channelTarget_contract (show (Uᴴ)ᴴ*Uᴴ=1 by
    rw [conjTranspose_conjTranspose];exact mul_eq_one_comm.mp hu) (channelTarget U X)
  rw [← channelTarget_compose,hu,target_identity] at hl
  exact le_antisymm (channelTarget_contract hu X) hl

theorem post_distance {Z : Mat (D × D)} (hc : Channel C) (hz : Channel Z)
    (hu : Uᴴ * U = 1) :
    echoHalfDiamond (channelTarget U C) (channelTarget U Z) = echoHalfDiamond C Z := by
  have he (X Y : Mat (D × D)) : channelTarget U X - channelTarget U Y =
      channelTarget U (X-Y) := by rw [channelTarget,channelTarget,channelTarget,
        Matrix.mul_sub,Matrix.sub_mul]
  simp only [echoHalfDiamond,compose_eval hc,compose_eval hz,he,post_norm hu]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
