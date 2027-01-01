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

public import Papers.quantum_learning_and_measurement.StopBridgeTerminalMean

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

theorem terminal_second (h : Stage m s) (hx : |x| ≤ radius m) :
    Y s x s.R ^ 2 ≤ 16 * perturb m s x * s.H * s.q (terminal s) := by
  have hh := s.grid.height_pos (t_lt s)
  have hp := s.positive
  have hy := mul_le_mul (Y_bound h hx (le_refl s.R))
    (height_le h (t_lt s)) hh.le (by positivity)
  rw [← tip_sq,tip,r,div_pow,one_pow,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity),← sq_abs (Y _ _ _),← mul_pow,perturb]
  exact (pow_le_pow_left₀ (by positivity) hy 2).trans_eq (by ring)

theorem terminal_mass (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    |endings s a θ (finalIndex s) - s.q (terminal s)| ≤ slack m * s.q (terminal s) := by
  have hp := s.law.nonneg _ (t_lt s)
  have he := perturb_nonneg m s (wrap (θ-a))
  rw [ending_last,mul_pow,tip_sq,add_sub_right_comm,
    ← mul_sub_one,add_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg hp]
  refine (add_le_add (terminal_second h hx)
    (mul_le_mul_of_nonneg_left (A_sq_close h hx (le_refl s.R)) hp)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (perturb_slack h hx) hp)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.H_ge he) hp]

theorem second_moment (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    |avg (distribution s a θ) (fun w => Z s w ^ 2) - tip s ^ 2| ≤ slack m * tip s ^ 2 := by
  rw [second,tip_sq]
  exact terminal_mass h hx

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
