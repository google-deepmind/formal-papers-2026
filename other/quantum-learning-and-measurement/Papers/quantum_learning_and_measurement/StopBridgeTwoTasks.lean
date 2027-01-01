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

public import Papers.quantum_learning_and_measurement.StopBridgeTwoRotations

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

/-- `stateLoss` is given by `traceNorm (copies n (installed S m U V) - copies n (state K V)) / 2`.
-/
def stateLoss {m : ℕ} (n : ℕ) (U : Mat D) (K : Matrix (B × ι) (Slots m D) ℂ)
    (S : Simulator D Unit B) (V : Mat D) :=
  traceNorm (copies n (installed S m U V) - copies n (state K V)) / 2

/-- `channelLoss` is given by `distance (many n (S.install m U V)) (many n (output K V))`. -/
def channelLoss {m : ℕ} (n : ℕ) (U : Mat D) (K : Matrix (B × ι) (Slots m D × A) ℂ)
    (S : Simulator D A B) (V : Mat D) :=
  distance (many n (S.install m U V)) (many n (output K V))

/-- `Around` is given by `Vᴴ * V = 1 ∧ ‖V - U‖ ≤ δ`. -/
def Around (U : Mat D) (δ : ℝ) (V : Mat D) := Vᴴ * V = 1 ∧ ‖V - U‖ ≤ δ

theorem common_lower (hm : 2 ≤ m) :
    ∃ K : Matrix (Qubit × Qubit) (Slots m Qubit × Qubit) ℂ, ChannelTest K ∧
      JointTester (fun _ : Unit => (channelSlice K plus)ᴴ * channelSlice K plus) ∧
      ∀ (n : ℕ) (δ : ℝ), 0 < n → 0 ≤ δ →
        (∀ S : Simulator Qubit Unit Qubit, ∃ V, Around 1 δ V ∧
          stateScale m n δ / 38880 ≤ stateLoss n 1 (channelSlice K plus) S V) ∧
        (∀ S : Simulator Qubit Qubit Qubit, ∃ V, Around 1 δ V ∧
          channelScale m n δ / 38880 ≤ channelLoss n 1 K S V) := by
  obtain ⟨K,hk,he⟩ := two_tester m
  refine ⟨K,hk,hk plus plus_unit,fun n δ hn hd => ⟨fun S => ?_,fun S => ?_⟩⟩
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_state hm hn hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [stateLoss,plus_output,he V hv]
    have hr : echoTwoPlus (choiOp (echoTwo m V)) = echoPlusOut (echoTwo m V) :=
      echoTwoPlus_choi _
    rw [hr]
    exact hh
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_channel hm hn hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [channelLoss,he V hv]
    exact hh

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
