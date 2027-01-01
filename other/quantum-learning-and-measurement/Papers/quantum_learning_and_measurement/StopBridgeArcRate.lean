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

public import Papers.quantum_learning_and_measurement.StopBridgeArcPathPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}

/-- `rate` is given by `log (1 / (1-ε^2))`. -/
def rate (ε : ℝ) := log (1 / (1-ε^2))

/-- `cost` is given by `1 + log (1/η) / rate ε`. -/
def cost (ε η : ℝ) := 1 + log (1/η) / rate ε

theorem endpoint (η : ℝ) : cost 1 η = 1 := by simp [cost,rate]

theorem positive (he : 1 / 2 < ε) (he' : ε < 1) : 0 < 1 - ε^2 := by
  nlinarith

theorem floor (he : 1 / 2 < ε) (he' : ε < 1) : 1/4 ≤ rate ε := by
  have hh := log_le_sub_one_of_pos (positive he he')
  rw [rate,one_div (1-ε^2),log_inv]
  nlinarith

theorem sqrt_bounds (he : 0 ≤ ε) (he' : ε < 1) :
    2 * √(1-ε^2) ≤ width ε ∧ width ε ≤ π * √(1-ε^2) := by
  rw [width,← sin_arccos]
  refine ⟨mul_le_mul_of_nonneg_left (sin_le (arccos_nonneg ε)) (by norm_num),?_⟩
  have hl := mul_le_sin (arccos_pos.mpr he').le (arccos_le_pi_div_two.mpr he)
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hl
  linarith

theorem scale_bound (he : 1 / 2 < ε) (he' : ε < 1) :
    scale (width ε) ≤ 30 * rate ε := by
  have hp := positive he he'
  have hz := sqrt_pos_of_pos hp
  have hh := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) hz)
    (sqrt_bounds (by linarith) he').1
  rw [log_mul (by norm_num) hz.ne',log_sqrt hp.le] at hh
  have hm := log_le_sub_one_of_pos (show 0 < 3*π/2 by positivity)
  rw [log_div (by positivity) (by norm_num)] at hm
  have hf := floor he he'
  rw [scale,log_div (by positivity) (width_pos he').ne',rate,one_div (1-ε^2),log_inv]
  rw [rate,one_div (1-ε^2),log_inv] at hf
  linarith [pi_lt_four]

theorem scale_lower (he : 1 / 2 < ε) (he' : ε < 1) :
    rate ε / 2 ≤ log (2*π*exp 1 / width ε) := by
  have hp := positive he he'
  have hz := sqrt_pos_of_pos hp
  have hh := log_le_log (width_pos he') (sqrt_bounds (by linarith) he').2
  rw [log_mul pi_pos.ne' hz.ne',log_sqrt hp.le] at hh
  rw [rate,one_div (1-ε^2),log_inv,log_div (by positivity) (width_pos he').ne',
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) pi_pos.ne']
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem interpolation_le (ha : 0 < α) :
    log (2*π*exp 1 / α) ≤ scale α := by
  rw [scale,log_div (by positivity) ha.ne',log_div (by positivity) ha.ne',
    log_mul (by positivity) (exp_pos _).ne',log_exp]
  have hh := log_le_log (by positivity) (by linarith [pi_pos] : 2*π ≤ 3*π)
  linarith

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
