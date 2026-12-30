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

public import Papers.quantum_learning_and_measurement.StopBridgeEvents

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


/-- `residual` is given by `phi s.reserve`. -/
def residual (s : State) := phi s.reserve

/-- `risk` is given by `phi m + phi (allowance m) * (timeRisk m s + costRisk m s)`. -/
def risk (m : ℕ) (s : State) :=
  phi m + phi (allowance m) * (timeRisk m s + costRisk m s)

variable {s : State}

lemma risk_base (h : Large m) (hb : s.reserve ≤ allowance m) (ha : ¬ s.active m) :
    residual s ≤ risk m s := by
  have hn := add_nonneg (timeRisk_nonneg m s) (costRisk_nonneg m s)
  by_cases hs : s.reserve ≤ m
  · exact (phi_mono hs).trans (le_add_of_nonneg_right (mul_nonneg (phi_nonneg _) hn))
  have hh : 1 ≤ timeRisk m s + costRisk m s := by
    by_cases hk : s.left = 0
    · exact (costRisk_high h hk).trans (le_add_of_nonneg_left (timeRisk_nonneg _ _))
    have ht : s.time < s.reserve.sqrt :=
      lt_of_not_ge fun ht => ha ⟨Nat.pos_of_ne_zero hk,lt_of_not_ge hs,ht⟩
    exact (timeRisk_high h hb ht).trans (le_add_of_nonneg_right (costRisk_nonneg _ _))
  exact (phi_mono hb).trans ((le_mul_of_one_le_right (phi_nonneg _) hh).trans
    (le_add_of_nonneg_left (phi_nonneg _)))

lemma risk_step (h : Large m) (hb : s.reserve ≤ allowance m) (ha : s.active m) :
    E s.reserve.sqrt (fun i => risk m (s.advance i)) ≤ risk m s := by
  have hl := Nat.sqrt_pos.mpr (h.positive.trans ha.2.1)
  unfold risk
  rw [E_add,E_const hl,E_mul,E_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (timeRisk_step h hb ha) (costRisk_step h hb ha)) (phi_nonneg _))

theorem expected_residual (h : Large m) (ht : Allowed m (allowance m) t) :
    terminal m (start m) t residual ≤ 64 * (allowance m:ℝ) :=
  (Allowed.envelope (s:=start m) ht (m:=m) le_rfl residual (risk m)
    (fun _ => risk_base h) (fun _ => risk_step h)).trans (expected_scale h)

theorem Allowed.earned (ht : Allowed s.time s.reserve t) (m : ℕ) :
    phi s.reserve - terminal m s t residual ≤ (funded m).value t s := by
  induction t generalizing s with
  | endRun =>
    have ha : ¬ s.active m := fun h => (State.active_positive h).ne' ht.end_time
    rw [ht.terminal_inactive ha,residual,sub_self]
    exact ht.nonneg m
  | node d u ih =>
    by_cases ha : s.active m
    · rw [ht.terminal_active ha,ht.advance ha]
      have hh := E_mono (L:=s.reserve.sqrt) (fun i hi =>
        ih i (s:=s.advance i) (ht.child (ht.attempts ha.2.2 hi)))
      rw [E_sub] at hh
      have he := phi_decrease ((Nat.zero_le m).trans_lt ha.2.1)
      change phi s.reserve - E s.reserve.sqrt (fun i => phi (s.advance i).reserve) ≤ _ at he
      linarith
    rw [ht.terminal_inactive ha,residual,sub_self]
    exact ht.nonneg m

theorem funded_lower (h : Large m) (ht : Allowed m (allowance m) t) :
    phi (allowance m) - 64 * (allowance m:ℝ) ≤ (funded m).value t (start m) :=
  (sub_le_sub_left (expected_residual h ht) _).trans (Allowed.earned (s:=start m) ht m)

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
