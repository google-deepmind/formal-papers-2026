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

public import Papers.quantum_learning_and_measurement.StopBridgeStage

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

namespace Stage
variable (h : Stage m s)
include h


theorem tol : 0 ≤ tolerance m ∧ tolerance m ≤ 4 := by
  refine ⟨by unfold tolerance; positivity,?_⟩
  have hm := h.real_pos
  have hx := pow_le_pow_left₀ (by norm_num) h.logs 4
  have hl := mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.log m))
  rw [tolerance,div_le_iff₀ (by positivity : 0 < Real.sqrt m)]
  linarith only [hl,h.sqrt_bound,sq_nonneg (Real.log m)]

theorem exponent : 4 * Real.log m ≤ sampleCount m * tolerance m ^ 2 / 32 := by
  have hm := h.real_pos
  have hp := h.log_pos
  have hn : (m:ℝ)/(2*Real.log m ^ 3) ≤ sampleCount m := Nat.le_ceil _
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (sq_nonneg (tolerance m))) (by norm_num))
  rw [tolerance,div_pow,Real.sq_sqrt hm.le]
  exact le_of_eq (by field_simp; ring)

theorem pilot (θ : ℝ) :
    event (fun z => observePair (sampleCount m) z θ)
      (fun z => radius m < |wrap (θ - estimate z)|) ≤ pilotCost m := by
  refine (pilot_tail θ h.tol.1 h.tol.2 h.sample).trans ?_
  have he := Real.exp_le_exp.mpr (neg_le_neg h.exponent)
  rw [Real.exp_neg (4 * _),show 4 * Real.log m = ((4:ℕ):ℝ)*Real.log m by norm_num,
    Real.exp_natCast_mul,Real.exp_log h.real_pos] at he
  rw [pilotCost,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem radius_bound (hx : |x| ≤ radius m) :
    (x*length m)^2 ≤ 16384 / Real.log m ^ 8 := by
  have hm := h.real_pos
  have hp := h.log_pos
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,radius,tolerance,mul_pow,div_pow,Real.sq_sqrt hm.le] at hh
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg (length m:ℝ))).trans ?_
  have hu := length_sq hp
  field_simp
  linarith only [hu]

theorem radius_small (hx : |x| ≤ radius m) :
    |x| * length m ≤ 1 := by
  have hp := h.log_pos
  have hh := pow_le_pow_left₀ (by norm_num) h.logs 8
  have ht : 16384 / Real.log m ^ 8 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (length m)),← abs_mul]
  simpa only [Real.sqrt_one] using Real.abs_le_sqrt ((h.radius_bound hx).trans ht)

end Stage
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
