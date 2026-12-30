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

public import Papers.quantum_learning_and_measurement.StopBridgeInitialLoss

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


open scoped Classical in
/-- `stopState` in the companion construction. -/
def stopState (m : ℕ) : State → List ℕ → State
  | s, [] => s
  | s, i :: l => if s.active m then stopState m (s.advance i) l else s

lemma stopState_inactive {s : State} (ha : ¬ s.active m) (l : List ℕ) :
    stopState m s l = s := by
  cases l <;> simp [stopState,ha]

/-- `terminal` is given by `(funded m).evaluate t s (fun l => f (stopState m s l))`. -/
def terminal (m : ℕ) (s : State) (t : Tree) (f : State → ℝ) :=
  (funded m).evaluate t s (fun l => f (stopState m s l))

variable {s : State} {d : Choices} {u : ℕ → Tree}

theorem terminal_records {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}
    (hp : (funded m).Runs t s P) :
    ∃ record : Ω → List ℕ, (∀ z, record z ∈ t.allowed) ∧
      ∀ f : State → ℝ, ∑ z, P z 0 * f (stopState m s (record z)) = terminal m s t f := by
  obtain ⟨record,hr,he⟩ := hp.decode
  exact ⟨record,hr,fun f => he (fun l => f (stopState m s l))⟩

lemma Allowed.terminal_inactive (h : Allowed s.time s.reserve t) (ha : ¬ s.active m)
    (f : State → ℝ) : terminal m s t f = f s := by
  obtain ⟨_,_,_,hp⟩ := Policy.realizes (h.valid m)
  obtain ⟨record,_,he⟩ := terminal_records hp
  rw [← he]
  simp only [stopState_inactive ha,← sum_mul,hp.qubit.law.total,one_mul]

lemma Allowed.terminal_active (h : Allowed s.time s.reserve (.node d u)) (ha : s.active m)
    (f : State → ℝ) :
    terminal m s (.node d u) f =
      E s.reserve.sqrt (fun i => terminal m (s.advance i) (u i) f) := by
  have hr : (funded m).rule s d =
      includeOnly (durations s.reserve.sqrt) (mass s.reserve.sqrt 0) :=
    ite_eq_left ha
  unfold terminal
  rw [Policy.evaluate,hr,include_sum (h.attempts ha.2.2)]
  simp only [stopState,ite_eq_left ha]
  rfl

lemma State.active_positive (ha : s.active m) : 0 < s.time :=
  (Nat.sqrt_pos.mpr ((Nat.zero_le m).trans_lt ha.2.1)).trans_le ha.2.2

lemma Allowed.active_node (h : Allowed s.time s.reserve t) (ha : s.active m) :
    ∃ d u, t = .node d u := by
  cases t with
  | endRun => exact ((State.active_positive ha).ne' h.end_time).elim
  | node d u => exact ⟨d,u,rfl⟩

lemma State.advance_le (s : State) (i : ℕ) : (s.advance i).reserve ≤ s.reserve :=
  Nat.sub_le _ _

lemma State.advance_left (ha : s.active m) (i : ℕ) : (s.advance i).left < s.left :=
  Nat.sub_lt ha.1 Nat.one_pos

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
