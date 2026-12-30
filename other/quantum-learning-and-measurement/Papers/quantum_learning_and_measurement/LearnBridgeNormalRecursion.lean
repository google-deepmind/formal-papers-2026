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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineMeasurable
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Gaussian moments from the real moment generating function
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open ProbabilityTheory

/-- Abbreviation for `gaussianReal 0 1`. -/
abbrev normal := gaussianReal 0 1
/-- Abbreviation for `normal.prod normal`. -/
abbrev seeds := normal.prod normal

/-- `tilt` is given by `∫ x, x^n * Real.exp (t*x) ∂normal`. -/
def tilt (n : ℕ) (t : ℝ) := ∫ x, x^n * Real.exp (t*x) ∂normal

theorem tilt_zero : tilt 0 = fun t => Real.exp (t^2 / 2) := by
  have h := mgf_fun_id_gaussianReal (μ := 0) (v := 1)
  funext t
  simpa [tilt,mgf,normal] using congrFun h t

theorem tilt_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (tilt n) (tilt (n+1) t) t :=
  hasDerivAt_integral_pow_mul_exp_real (X := id) (μ := normal) (t := t)
    (by simp [normal]) n

theorem tilt_one (t : ℝ) : tilt 1 t = t * tilt 0 t := by
  have h := tilt_derivative 0 t
  rw [tilt_zero] at h
  rw [h.unique (((hasDerivAt_id' t).pow 2).div_const 2 |>.exp),tilt_zero,Pi.pow_apply]
  ring

theorem tilt_rec (n : ℕ) (t : ℝ) :
    tilt (n+2) t = (n+1:ℝ) * tilt n t + t * tilt (n+1) t := by
  induction n generalizing t with
  | zero =>
    have h := tilt_derivative 1 t
    rw [show tilt 1 = _ from funext tilt_one] at h
    rw [h.unique ((hasDerivAt_id' t).mul (tilt_derivative 0 t))]
    simp
  | succ n ih =>
    have h := tilt_derivative (n+2) t
    have e : tilt (n+2) = fun t => (n+1:ℝ)*tilt n t + t*tilt (n+1) t := funext ih
    rw [e] at h
    rw [h.unique (((tilt_derivative n t).const_mul (n+1:ℝ)).add
      ((hasDerivAt_id' t).mul (tilt_derivative (n+1) t)))]
    push_cast
    ring

theorem normal_rec (n : ℕ) :
    (∫ x, x^(n+2) ∂normal) = (n+1:ℝ) * ∫ x, x^n ∂normal := by
  simpa [tilt] using tilt_rec n 0

theorem normal_power (n : ℕ) : Integrable (fun x => x^n) normal := by
  by_cases hn : n = 0
  · simp [hn]
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (n:ℝ≥0∞)
    (by simp)).integrable_norm_pow hn
  exact h.mono' (by fun_prop) (Eventually.of_forall fun x => (norm_pow x n).le)

theorem normal_two : (∫ x, x^2 ∂normal) = 1 := by
  simpa using normal_rec 0

theorem normal_four : (∫ x, x^4 ∂normal) = 3 := by
  have h := normal_rec 2
  rw [normal_two] at h
  norm_num at h
  exact h

theorem normal_six : (∫ x, x^6 ∂normal) = 15 := by
  have h := normal_rec 4
  rw [normal_four] at h
  norm_num at h
  exact h


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
