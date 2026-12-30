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

public import Papers.quantum_learning_and_measurement.StopBridgeCarryBounds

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

/-- `residue` is given by `Y s x i - x / 2 * R s i`. -/
def residue (s : Schedule) (x : ℝ) (i : ℕ) := Y s x i - x / 2 * R s i

/-- `curvature` is given by `2 * |x|^3 * (length m:ℝ) * s.H`. -/
def curvature (m : ℕ) (s : Schedule) (x : ℝ) := 2 * |x|^3 * (length m:ℝ) * s.H

theorem horizontal_error (h : Stage m s) (hx : |x| ≤ radius m) (hi : i < s.R) :
    |(u s x i - 1) * Y s x i| ≤ curvature m s x * s.grid.width i := by
  have hw := s.grid.width_pos hi
  rw [abs_mul,curvature]
  exact (mul_le_mul (u_small h hi x) (Y_bound h hx hi.le) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem vertical_error (h : Stage m s) (hx : |x| ≤ radius m) (hi : i < s.R) :
    |z s x i * (A s x i - 1) + (z s x i - s.grid.width i*x/2)| ≤
      7 * |x| * perturb m s x * s.grid.width i := by
  have hw := s.grid.width_pos hi
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul (z_bound hi x) (A_close h hx hi.le)
    (abs_nonneg _) (by positivity)) (z_small h hi x)).trans ?_
  rw [perturb]
  linarith only [mul_le_mul_of_nonneg_left h.H_ge
    (show 0 ≤ s.grid.width i * (length m:ℝ)^2 * |x|^3 by positivity)]

theorem residue_step (h : Stage m s) (hx : |x| ≤ radius m) (hi : i < s.R) :
    |residue s x (i+1)| ≤ |residue s x i| + (curvature m s x * s.grid.width i +
      7 * |x| * perturb m s x * (s.grid.width i * r s i)) := by
  have he : residue s x (i+1) = residue s x i + ((u s x i - 1) * Y s x i +
      (z s x i * (A s x i - 1) + (z s x i - s.grid.width i*x/2)) * r s i) := by
    rw [residue,residue,Y_succ,R_succ]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (le_refl _) ((abs_add_le _ _).trans
    (add_le_add (horizontal_error h hx hi) ?_)))
  rw [abs_mul,abs_of_pos (r_pos hi),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (vertical_error h hx hi) (r_pos hi).le

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
