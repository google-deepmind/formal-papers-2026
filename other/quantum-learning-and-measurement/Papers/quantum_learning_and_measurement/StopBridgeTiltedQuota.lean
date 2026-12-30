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

public import Papers.quantum_learning_and_measurement.StopBridgeTerminalMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

theorem ending_close (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) (j : Fin s.R) :
    |endings s a θ j - s.q j| ≤ slack m * s.q j := by
  have hj : j.val ≤ terminal s := Nat.le_sub_one_of_lt j.isLt
  rcases hj.eq_or_lt with hj | hj
  · rw [show j = finalIndex s from Fin.ext hj]
    exact terminal_mass h hx
  have hp := s.law.nonneg _ j.isLt
  have he := perturb_nonneg m s (wrap (θ-a))
  have hh : 18 * perturb m s (wrap (θ-a)) ≤ slack m :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left h.H_ge he,he]) (perturb_slack h hx)
  rw [ending_early a θ j hj,← mul_sub_one,abs_mul,abs_of_nonneg hp,mul_comm (slack m)]
  exact mul_le_mul_of_nonneg_left ((A_sq_close h hx j.isLt).trans hh) hp

theorem ending_near (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    Near m s (endings s a θ) := by
  intro j
  have hj := (le_abs_self _).trans ((ending_close h hx j).trans
    (mul_le_mul_of_nonneg_right h.margin (s.law.nonneg _ j.isLt)))
  linarith only [hj]

theorem ending_chance (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    chance (endings s a θ) (Over m s) ≤ tailBound m :=
  h.estimates.quota h.large (by linarith [h.logs]) (ending_mass s a θ) (ending_near h hx)

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
