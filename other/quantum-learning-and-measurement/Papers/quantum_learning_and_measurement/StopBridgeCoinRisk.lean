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

public import Papers.quantum_learning_and_measurement.StopBridgeCoin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Coin
open Declared

variable (L : ℕ) (h : 0 < L)

/-- `whole` is given by `S.all (Flexible (pulses L h).segments)`. -/
def whole (S : Schedules Piece) :=
  S.all (Flexible (pulses L h).segments)

/-- `centered` is given by `if i then (1 / ((L : ℝ) + 1), L / ((L : ℝ) + 1)) else (L / ((L : ℝ) +
1), 1 / ((L : ℝ) + 1))`. -/
def centered (i : Bool) : E :=
  if i then (1 / ((L : ℝ) + 1), L / ((L : ℝ) + 1))
  else (L / ((L : ℝ) + 1), 1 / ((L : ℝ) + 1))

/-- `fixedRisk` is given by `1 / (L : ℝ)^2 + 1 / L`. -/
def fixedRisk (L : ℕ) := 1 / (L : ℝ)^2 + 1 / L

theorem centered_unit (i : Bool) : g (centered L i) = 1 := by
  cases i <;> simp [target,centered] <;> field_simp
  ring

theorem centered_value (i : Bool) :
    (fixed L i).value (pulses L h).segments (centered L i) = (L : ℝ)^2 / (L+1) := by
  rw [fixed_value]
  cases i <;> simp [information,centered] <;> field_simp
  ring

theorem centered_minimum (i : Bool) (v : E) (hv : g v = 1) :
    (L : ℝ)^2 / (L+1) ≤ (fixed L i).value (pulses L h).segments v := by
  rw [fixed_value]
  have ht : (L : ℝ)^2 * (v.1+v.2)^2 = (L : ℝ)^2 := by
    rw [← target,hv,one_pow,mul_one]
  apply (div_le_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mpr
  have hl : 0 ≤ (L : ℝ) := by positivity
  cases i
  · simp only [information,Bool.false_eq_true,ite_false]
    linarith only [ht,mul_nonneg hl (sq_nonneg (v.1 - L*v.2))]
  · simp only [information,ite_true]
    linarith only [ht,mul_nonneg hl (sq_nonneg ((L : ℝ)*v.1-v.2))]

theorem fixed_optimum (i : Bool) :
    IsLeast (risks (whole L h (fixed L i)) g) (fixedRisk L) := by
  have he := centered_value L h i
  have hp : 0 < (L : ℝ)^2 / (L+1) := by positivity
  have hm := (((fixed L i).flexible (pulses L h).segments).optimal
    (centered_unit L i) (hp.trans_eq he.symm)
    (fun v hv => he.trans_le (centered_minimum L h i v hv))).1
  rw [he,show 1 / ((L : ℝ)^2 / (L + 1)) = fixedRisk L by unfold fixedRisk; field_simp; ring] at hm
  exact hm

theorem energy_pos (h : 0 < L) : 0 < energy L := by unfold energy; positivity

theorem optimum :
    IsLeast (risks (whole L h (schedules L)) g) (4 / energy L) := by
  have he := midpoint_value L h
  have hp := energy_pos L h
  have hm := (((schedules L).flexible (pulses L h).segments).optimal
    midpoint_unit ((show 0 < energy L / 4 by positivity).trans_eq he.symm)
    (fun v hv => he.trans_le (midpoint_minimum L h v hv))).1
  rw [he,show 1 / (energy L / 4) = 4 / energy L by ring] at hm
  exact hm

theorem improvement (h : 0 < L) :
    fixedRisk L / (4 / energy L) = ((L : ℝ)+1)^2 / (4*L) := by
  have hp := energy_pos L h
  unfold fixedRisk
  field_simp
  unfold energy
  ring

theorem unbounded :
    Filter.Tendsto (fun m : ℕ => fixedRisk m / (4 / energy m)) Filter.atTop Filter.atTop := by
  have hh : Filter.Tendsto (fun m : ℕ => (m : ℝ) / 4) Filter.atTop Filter.atTop := by
    simp only [div_eq_mul_inv]
    exact Filter.Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' _ ?_ hh
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  rw [improvement m hm]
  apply (le_div_iff₀ (by positivity : 0 < 4*(m:ℝ))).mpr
  nlinarith

end Coin
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
