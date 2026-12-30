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

public import Papers.quantum_learning_and_measurement.CertFiniteFlag

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One forward call with no postselection and no retained flag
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

/-- `resets` is given by `Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr u)`. -/
def resets (D : Type) (u : J) : Aux D → Lab J :=
  Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr u)

/-- `oneCall` is given by `channelMap (decoder o (encode r V)) (channelMap (fun i => flagged (K
i)) (encode r V * ρ * (encode r V)ᴴ))`. -/
def oneCall (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (ρ : Mat (Lab J)) : Mat (Lab J) :=
  channelMap (decoder o (encode r V))
    (channelMap (fun i => flagged (K i)) (encode r V * ρ * (encode r V)ᴴ))

theorem oneCall_state (hk : ∑ i, (K i)ᴴ * K i = 1) (hr : ‖r‖ = 1)
    (hv : Vᴴ * V = 1) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (o : Aux D → Lab J) :
    (oneCall K r V o ρ).PosSemidef ∧ (oneCall K r V o ρ).trace = 1 := by
  have he := encode_unit hr hv
  refine ⟨channelMap_positive _ (channelMap_positive _ (hp.mul_mul_conjTranspose_same _)),?_⟩
  rw [oneCall,channelMap_trace (decode_complete o he),channelMap_trace (flag_family hk),
    trace_mul_cycle,he,Matrix.one_mul,ht]

theorem oneCall_off (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (ρ : Mat (Lab J)) (i : J) :
    oneCall K r V o ρ (.inr i) (.inl ()) =
      ∑ j, (((encode r V)ᴴ * (flagged (K j) * encode r V)) *
        ρ * ((encode r V)ᴴ * (flagged (K j) * encode r V))ᴴ) (.inr i) (.inl ()) := by
  rw [oneCall,decoder_off o (by simp),channelMap,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
