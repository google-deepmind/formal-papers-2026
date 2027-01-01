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

public import Papers.quantum_learning_and_measurement.StopBridgeCarryMoments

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


theorem u_bound (s : Schedule) (x : ℝ) (i : ℕ) : |u s x i| ≤ 1 :=
  Real.abs_cos_le_one _

theorem z_bound (hi : i < s.R) (x : ℝ) :
    |z s x i| ≤ s.grid.width i * |x| := by
  have hw := s.grid.width_pos hi
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_div,abs_mul,abs_of_pos hw,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_self (by positivity) (by norm_num)

theorem u_small (h : Stage m s) (hi : i < s.R) (x : ℝ) :
    |u s x i - 1| ≤ s.grid.width i * length m * |x|^2 := by
  have ht := chord_small (s.grid.width i*x/2)
  have hw := s.grid.width_pos hi
  rw [u,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),sq_abs]
  rw [chord] at ht
  have hh := mul_le_mul_of_nonneg_right (width_le h hi)
    (show 0 ≤ s.grid.width i * x^2 by positivity)
  linarith only [ht,hh,sq_nonneg (s.grid.width i*x)]

theorem z_small (h : Stage m s) (hi : i < s.R) (x : ℝ) :
    |z s x i - s.grid.width i*x/2| ≤ s.grid.width i * (length m:ℝ)^2 * |x|^3 := by
  have hw := s.grid.width_pos hi
  refine (sin_cube _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos hw,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (width_le h hi) 2)
    (show 0 ≤ s.grid.width i * |x|^3 by positivity)
  linarith only [hh,show 0 ≤ s.grid.width i^3 * |x|^3 by positivity]

/-- `perturb` is given by `|x|^2 * (length m:ℝ)^2 * s.H`. -/
def perturb (m : ℕ) (s : Schedule) (x : ℝ) := |x|^2 * (length m:ℝ)^2 * s.H

theorem perturb_nonneg (m : ℕ) (s : Schedule) (x : ℝ) : 0 ≤ perturb m s x :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) s.positive.le

theorem perturb_rate (h : Stage m s) (hx : |x| ≤ radius m) :
    perturb m s x ≤ 16384 / Real.log m ^ 7 := by
  have hp := h.log_pos
  have hh := h.radius_bound hx
  rw [perturb,sq_abs,← mul_pow]
  refine (mul_le_mul hh h.high s.positive.le (by positivity)).trans_eq ?_
  field_simp

theorem perturb_small (h : Stage m s) (hx : |x| ≤ radius m) :
    6 * perturb m s x ≤ 1 := by
  have hp := h.log_pos
  refine (mul_le_mul_of_nonneg_left (perturb_rate h hx) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [← mul_div_assoc,div_le_one (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) h.logs 7]

theorem perturb_tilt (h : Stage m s) (hx : |x| ≤ radius m) :
    42 * perturb m s x ≤ tilt m := by
  have hp := h.log_pos
  refine (mul_le_mul_of_nonneg_left (perturb_rate h hx) (by norm_num : (0:ℝ) ≤ 42)).trans ?_
  rw [← mul_div_assoc,tilt]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem perturb_slack (h : Stage m s) (hx : |x| ≤ radius m) :
    34 * perturb m s x * s.H ≤ slack m := by
  have hp := h.log_pos
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (perturb_rate h hx)
    (by norm_num : (0:ℝ) ≤ 34)) h.high s.positive.le (by positivity)).trans ?_
  rw [slack]
  field_simp
  norm_num

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
