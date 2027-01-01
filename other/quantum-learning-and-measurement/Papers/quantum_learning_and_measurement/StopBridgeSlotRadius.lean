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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotStateTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

open QuantumLearning.Block.Lower

omit [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι] in
theorem pad (P : ι → Matrix B A ℂ) :
    applyK (fun i : Option ι => i.elim 0 P) = applyK P := by
  ext C : 1
  rw [applyK_eval,Fintype.sum_option,applyK_eval]
  simp

theorem StateExperiment.radius {H : Operation (Slots m D) B} (hf : StateExperiment H)
    (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, Matches U (source ∘ S.install m U) (original H) ∧
      ∀ (n : ℕ) (δ : ℝ) (V : Mat D), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        traceNorm (copies n (source (S.install m U V)) - copies n (original H V)) / 2 ≤
          3/2 * stateScale m n δ := by
  classical
  obtain ⟨_,_,K,ht,he⟩ := hf.as_test
  rw [← he]
  exact state_upper hm ht hu

theorem Experiment.radius [Nonempty B] (hf : Experiment F) (hm : 0 < m)
    (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Matches U (S.install m U) (original F) ∧
      ∀ (n : ℕ) (δ : ℝ) (V : Mat D), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        distance (many n (S.install m U V)) (many n (original F V)) ≤
          3/2 * channelScale m n δ ∧
        ∀ (κ η : Type) [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
          (G H : Mat κ → Mat η), Network (S.install m U V) (original F V) n G H →
            ∀ X, traceNorm (G X - H X) / 2 ≤ (3/2 * channelScale m n δ) * traceNorm X := by
  obtain ⟨P,rfl⟩ := kraus hf.complete.positive
  let Q := fun i => Option.elim i 0 P
  have ht : ChannelTest (memory Q) := (test_iff Q).mpr (by rw [show applyK Q = _ from pad P]; exact
      hf)
  have he : Radius.output (memory Q) = original (applyK P) := by
    rw [funext (memory_output Q),show applyK Q = _ from pad P]
  rw [← he]
  exact channel_upper hm ht hu

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
