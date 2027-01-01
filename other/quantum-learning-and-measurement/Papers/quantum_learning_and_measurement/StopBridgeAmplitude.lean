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

public import Papers.quantum_learning_and_measurement.StopBridgeSmallTurn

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

/-- `drift` is given by `6 * |x|^2 * (length m:ℝ) * s.H`. -/
def drift (m : ℕ) (s : Schedule) (x : ℝ) := 6 * |x|^2 * (length m:ℝ) * s.H

theorem drift_full (m : ℕ) (s : Schedule) (x : ℝ) :
    drift m s x * (length m:ℝ) = 6 * perturb m s x := by
  rw [drift,perturb]
  ring

theorem drift_reached (h : Stage m s) (hi : i ≤ s.R) (x : ℝ) :
    drift m s x * s.grid.b i ≤ 6 * perturb m s x := by
  rw [← drift_full]
  exact mul_le_mul_of_nonneg_left (reached h hi) (mul_nonneg (by positivity) s.positive.le)

theorem a_step (h : Stage m s) (hi : i < s.R) (ha : |A s x i| ≤ 2)
    (hy : |Y s x i| ≤ 2 * |x| * s.H) :
    |A s x (i+1) - 1| ≤ |A s x i - 1| + drift m s x * s.grid.width i := by
  have hh := s.grid.height_pos hi
  have hw := s.grid.width_pos hi
  rw [A_succ,show u s x i * A s x i - z s x i * Y s x i * s.grid.height i - 1 =
    (A s x i - 1) + ((u s x i - 1) * A s x i - z s x i * Y s x i * s.grid.height i) by ring]
  refine (abs_add_le _ _).trans (add_le_add (le_refl _) ((abs_sub _ _).trans ?_))
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hh,drift]
  have hp := s.positive
  refine (add_le_add (mul_le_mul (u_small h hi x) ha (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (z_bound hi x) hy (abs_nonneg _) (by positivity))
      (height_le h hi) hh.le (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.H_ge
    (show 0 ≤ s.grid.width i * (length m:ℝ) * |x|^2 by positivity)]

theorem y_step (hi : i < s.R) (ha : |A s x i| ≤ 2) :
    |Y s x (i+1)| ≤ |Y s x i| + 2 * |x| * (s.grid.width i * r s i) := by
  have hr := r_pos hi
  have hw := s.grid.width_pos hi
  rw [Y_succ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hr]
  refine add_le_add (mul_le_of_le_one_left (abs_nonneg _) (u_bound _ _ _)) ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (z_bound hi x) hr.le)
    ha (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
