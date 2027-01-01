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

public import Papers.quantum_learning_and_measurement.StopBridgeResidual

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

theorem residue_bound (h : Stage m s) (hx : |x| ≤ radius m) (hi : i ≤ s.R) :
    |residue s x i| ≤ curvature m s x * s.grid.b i + 7 * |x| * perturb m s x * R s i := by
  induction i with
  | zero => simp [residue,Y_start,s.grid.origin,R_zero]
  | succ i ih =>
    refine (residue_step h hx hi).trans ((add_le_add (ih (Nat.le_of_succ_le hi))
      (le_refl _)).trans_eq ?_)
    rw [← width_sum,R_succ]
    ring

theorem terminal_Y (h : Stage m s) (hx : |x| ≤ radius m) :
    |Y s x s.R - x / 2 * s.H| ≤ 9 * |x| * perturb m s x * s.H := by
  have hb := residue_bound h hx (le_refl s.R)
  rw [residue,R_total] at hb
  have hc : 0 ≤ curvature m s x := mul_nonneg (by positivity) s.positive.le
  refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (reached h (le_refl s.R)) hc) (le_refl _)).trans ?_)
  have hh := mul_le_mul_of_nonneg_left h.H_ge (mul_nonneg hc (Nat.cast_nonneg (length m)))
  rw [curvature,perturb]
  rw [curvature] at hh
  linarith only [hh]

theorem terminal_mean (h : Stage m s) (hx : |x| ≤ radius m) :
    |2 * A s x s.R * Y s x s.R - x * s.H| ≤ tilt m * |x| * s.H := by
  have he : 2 * A s x s.R * Y s x s.R - x * s.H =
      2 * A s x s.R * (Y s x s.R - x / 2 * s.H) + (A s x s.R - 1) * (x * s.H) := by ring
  have hp := s.positive
  have ht := perturb_nonneg m s x
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
    (A_bound h hx (le_refl s.R)) (by norm_num : (0:ℝ) ≤ 2))
      (terminal_Y h hx) (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_right (A_close h hx (le_refl s.R)) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (perturb_tilt h hx) (abs_nonneg x)) hp.le)
  exact le_of_eq (by ring)

theorem mean_bound (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    |avg (distribution s a θ) (Z s) / (tip s * s.H) - wrap (θ-a)| ≤
      tilt m * |wrap (θ-a)| := by
  have hp := s.positive
  have hr := tip_pos s
  rw [first,show 2 * tip s * A s (wrap (θ-a)) s.R * Y s (wrap (θ-a)) s.R /
      (tip s * s.H) - wrap (θ-a) =
      (2 * A s (wrap (θ-a)) s.R * Y s (wrap (θ-a)) s.R - wrap (θ-a) * s.H) / s.H by
    field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact terminal_mean h hx

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
