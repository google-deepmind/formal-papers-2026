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

public import Papers.quantum_learning_and_measurement.StopBridgeIdeal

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

theorem total_bias (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    (avg (fun ω => ideal s (attempts m) a ω θ) (score s (attempts m)) /
      scale s (attempts m) - wrap (θ-a))^2 ≤ miss m := by
  have hn : (0:ℝ) < attempts m := Nat.cast_pos.mpr h.n_pos
  rw [scale,total_first,mul_div_mul_left _ _ hn.ne']
  have hb := pow_le_pow_left₀ (abs_nonneg _) (mean_bound h hx) 2
  rw [sq_abs] at hb
  exact hb.trans (h.bias_charge hx)

theorem variance_charge (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) :
    varianceOf (fun ω => ideal s (attempts m) a ω θ) (score s (attempts m)) /
      scale s (attempts m)^2 ≤ (1 + slack m) / precision m s := by
  have hn : (0:ℝ) < attempts m := Nat.cast_pos.mpr h.n_pos
  have hp := s.positive
  have hr := tip_pos s
  refine (div_le_div_of_nonneg_right (total_variance h hx (attempts m))
    (sq_nonneg _)).trans_eq ?_
  rw [scale,precision]
  field_simp

theorem ideal_risk {d : ℝ → ℝ} (hd : Loss d) (h : Stage m s)
    (hx : |wrap (θ - a)| ≤ radius m) :
    risk d (ideal s (attempts m) a) (estimate s (attempts m) a) θ ≤ budget m s := by
  have hh := ideal_mass s (attempts m) a θ
  refine (hh.mono (fun ω => hd.correct (score s (attempts m) ω / scale s (attempts m)) θ a)).trans
      ?_
  rw [mean_sq_error hh,budget]
  exact add_le_add (variance_charge h hx) (total_bias h hx)

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
