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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewStateReadout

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

/-- `statePredictions` is given by `stateUses N ξ X Y ∧ ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m
L → sSup (broadErrors V L X Y) ≤ min 1 (margin (dim V) N ξ m)`. -/
def statePredictions (V : Submodule ℝ (Mat A)) (N : ℕ) (ξ : ℝ) (X Y : Mat A) :=
  stateUses N ξ X Y ∧
    ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
      sSup (broadErrors V L X Y) ≤ min 1 (margin (dim V) N ξ m)

theorem state_calibrated (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (hn : 0 < N) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval A (Model (states A)), Lab (states A) 1 N P ∧ FiniteLaw (states A) P ∧
      ∀ X, proc (states A) X →
        P X (miss (fun W => statePredictions (states A) N ξ X W.val)) ≤ ξ := by
  obtain ⟨p,hp,h⟩ := states_only A hn hξ hξ'
  refine ⟨p,hp,hp.finite,fun X hx => hp.improve hx ?_ (h X hx)⟩
  intro W hw
  refine ⟨hw,fun m L hs => ?_⟩
  rw [errors_eq hs hx W.prop]
  exact state_all hx W.prop hw hs

open QuantumLearning.CombFactor

theorem state_physical {p : List Port}
    (ha : inputDim p = 1) (ho : outputDim p ≠ 0)
    (hn : 0 < N) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ (q : Instrument p (Model (portSpace p))) (model : Model (portSpace p) → Circuit p),
      Procedure p 1 N q ∧
      (∀ W s, (model W).ValidAt s ∧ (model W).scaled s = W.val) ∧
      ∀ (c : Circuit p) (s : ℂ), c.ValidAt s →
        q c s (miss (fun W => statePredictions (portSpace p) N ξ (c.scaled s) W.val)) ≤ ξ := by
  have hi : inputDim p ≠ 0 := by omega
  let _ := history_nonempty p hi ho
  have hp : ∃ P : Eval (CombFactor.history p) (Model (portSpace p)), Lab (portSpace p) 1 N P ∧
      FiniteLaw (portSpace p) P ∧ ∀ X, proc (portSpace p) X →
        P X (miss (fun W => statePredictions (portSpace p) N ξ X W.val)) ≤ ξ := by
    rw [port_states ha]
    exact state_calibrated _ hn hξ hξ'
  obtain ⟨u,hu,_,h⟩ := hp
  obtain ⟨q,hq,hqp⟩ := hu.implement hi ho
  choose model hm using fun W : Model (portSpace p) => portProcess_realized hi ho W.prop
  exact ⟨q,model,hq,hm,fun c s hc => by rw [hqp c s hc]; exact h _ (c.physical s hc)⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
