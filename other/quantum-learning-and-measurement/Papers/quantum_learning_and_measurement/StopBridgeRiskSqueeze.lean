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

public import Papers.quantum_learning_and_measurement.StopBridgeInformationRatios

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

open Carry
variable (S : Sequence)

variable {d : ℝ → ℝ}

theorem declared_asymptotic (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d false (full m (S.schedule m)) *
      declaredPrecision m (S.schedule m)) atTop (𝓝 1) := by
  have hl := (declared_ratio S).inv₀ one_ne_zero
  have hu := ((rest_ratio S).inv₀ one_ne_zero).add (declared_penalty S)
  rw [inv_one] at hl
  rw [inv_one,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [stages S] with m h
    have hh := mul_le_mul_of_nonneg_right (h.declared_risk hd ht).1 h.declared_pos.le
    rw [one_div,inv_mul_eq_div] at hh
    rw [inv_div]
    exact hh
  filter_upwards [stages S] with m h
  have hh := mul_le_mul_of_nonneg_right (h.declared_risk hd ht).2 h.declared_pos.le
  rw [add_mul,one_div,inv_mul_eq_div] at hh
  rw [inv_div]
  exact hh

theorem stopped_asymptotic (hd : Loss d) (ht : Continuous d) :
    Tendsto (fun m => minimax d true (full m (S.schedule m)) *
      precision m (S.schedule m)) atTop (𝓝 1) := by
  have hl := (stopped_ratio S).inv₀ one_ne_zero
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).add slack_limit).add (penalty_limit S)
  rw [inv_one] at hl
  rw [add_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [stages S] with m h
    have hh := mul_le_mul_of_nonneg_right (h.stopped_risk hd ht).1 (precision_pos h).le
    rw [one_div,inv_mul_eq_div] at hh
    rw [inv_div]
    exact hh
  filter_upwards [stages S] with m h
  have hh := mul_le_mul_of_nonneg_right (h.stopped_risk hd ht).2 (precision_pos h).le
  rw [add_mul,div_mul_cancel₀ _ (precision_pos h).ne'] at hh
  exact hh

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
