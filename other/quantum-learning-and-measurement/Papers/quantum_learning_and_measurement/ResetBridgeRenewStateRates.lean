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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewStateCalibration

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

theorem states_funded (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (hn : 0 < N) (hr : 0 < R) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (he : 0 < ε)
    (hl : Schedules m L) (hu : Fit.enough (dim (states A)) (ξ / 2) (12 * m) ε ≤ N) :
    N ∈ labCosts (states A) L R ε ξ := by
  obtain ⟨p,hp,h⟩ := states_sufficient A hn (half_pos hξ) (by linarith) he
  refine ⟨p,memory hp hr,fun X hx => ?_⟩
  have hh : ∀ l ∈ ({[m]} : Set (List ℕ)), (l.sum:ℝ) ≤ 12*m := by
    simp only [Set.mem_singleton_iff]
    rintro l rfl
    simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine (hp.improve hx ?_ (h _ _ (by positivity) hh hu X hx)).trans (by linarith)
  exact fun W hw => (one_test hx W.prop hl).trans hw

theorem state_rate (hd : 1 < Fintype.card A) (hl : Schedules m L)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1 / 32) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Rates (states A) L R ε ξ m := by
  refine of_bounds he ?_ ?_
  · rcases Nat.eq_zero_or_pos m with hm|hm
    · subst m
      exact ⟨0,zero_cost (Testing.State.proper A) hξ.le he.le hl R,by simp⟩
    have hw : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨_,states_funded A (Nat.succ_pos _) hr hξ (by linarith) he hl (Nat.le_succ _),
      paid _ ξ he (by linarith) hw⟩
  intro N hN
  obtain ⟨_,_,hf⟩ := state_flag hd
  have ht := flag_cost hN hf hl he hs hξ'.le
  linarith only [ht, show 0 ≤ (N:ℝ)*ε^2 by positivity]

open QuantumLearning.CombFactor

theorem states_stopcost {p : List Port} (hi : inputDim p = 1)
    (ho : 1 < outputDim p) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    0 < lowerFactor ξ ∧ 0 < ceilingFactor (portSpace p) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/32 →
        ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
          Rates (portSpace p) L R ε ξ m := by
  let _ := history_nonempty p (by omega) (by omega)
  have hd : 1 < Fintype.card (CombFactor.history p) := by rwa [history_size,hi,one_mul]
  rw [port_states hi]
  exact ⟨lower_positive hξ',ceiling_positive _ _,fun _ _ hr he hs _ _ hl =>
    state_rate hd hl hr he hs hξ hξ'⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
