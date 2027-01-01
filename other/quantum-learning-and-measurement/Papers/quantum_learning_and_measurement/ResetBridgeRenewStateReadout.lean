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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDetect

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

open Testing.State

theorem Future.state_readout (h : Future (states A) L P) (hs : Schedules m L) :
    ∃ G : Ω → Mat (Fin m → A), POVM G ∧
      ∀ y ρ, P y (Testing.State.process ρ) = rp (G y) (copies m ρ) := by
  obtain ⟨H,hp,hn,rfl⟩ := h.test hs
  let a := (Fintype.card (Fin m → A) : ℂ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun y => a • H y,⟨fun y => (hp y).smul (by unfold a; positivity),?_⟩,?_⟩
  · rw [← Finset.smul_sum,joint_flat.mp hn]
    exact smul_inv_smul₀ ha _
  intro y ρ
  simp only [outcomes,id_eq,scale_copies]
  simp only [Testing.State.process,rp,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem Broad.state_readout (h : Broad (states A) L P) (hs : Schedules m L) :
    ∃ G : Ω → Mat (Fin m → A), POVM G ∧
      ∀ y ρ, ρ.PosSemidef → ρ.trace = 1 →
        P y (Testing.State.process ρ) = rp (G y) (copies m ρ) := by
  obtain ⟨Q,hq,he⟩ := h.finite hs
  obtain ⟨G,hG,hd⟩ := hq.state_readout hs
  exact ⟨_,hG,fun y ρ hp ht => (he _ _ (process_valid hp ht)).symm.trans (hd y ρ)⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
