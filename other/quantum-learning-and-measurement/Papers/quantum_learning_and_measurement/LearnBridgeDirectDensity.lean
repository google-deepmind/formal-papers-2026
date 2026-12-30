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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectPinsker
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Likelihood ratio of two centered constant Gaussian fields
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable {v w : ℝ≥0}

open scoped Classical in
/-- Abbreviation for `gaussianReal 0 v`. -/
abbrev field (v : ℝ≥0) := gaussianReal 0 v

open scoped Classical in
theorem field_ac (hv : v ≠ 0) (hw : w ≠ 0) : field v ≪ field w :=
  (gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hw)

open scoped Classical in
theorem log_density (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal 0 v x) =
      -(Real.log (2 * Real.pi) + Real.log v)/2 - x^2 / (2 * v) := by
  rw [gaussianPDFReal,sub_zero,Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_inv,Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

open scoped Classical in
/-- `delta` is given by `(1/(2*(w:ℝ)) - 1/(2*(v:ℝ)))`. -/
def delta (v w : ℝ≥0) := (1/(2*(w:ℝ)) - 1/(2*(v:ℝ)))

open scoped Classical in
/-- `logTerm` is given by `Real.log ((v:ℝ)/w) / 2`. -/
def logTerm (v w : ℝ≥0) := Real.log ((v:ℝ)/w) / 2

open scoped Classical in
theorem field_llr (hv : v ≠ 0) (hw : w ≠ 0) :
    llr (field v) (field w) =ᵐ[field v] fun x => delta v w * x^2 - logTerm v w := by
  apply (gaussianReal_absolutelyContinuous 0 hv).ae_le
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := volume) (field_ac hv hw),
    rnDeriv_gaussianReal 0 v,rnDeriv_gaussianReal 0 w] with x hx hxv hxw
  rw [Pi.mul_apply,field,field,hxv,hxw] at hx
  have hd := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_mul,toReal_gaussianPDF,toReal_gaussianPDF] at hd
  have hr := (eq_div_iff (gaussianPDFReal_pos _ _ _ hw).ne').mpr hd
  rw [llr_def]
  simp only [field,hr]
  rw [Real.log_div (gaussianPDFReal_pos _ _ _ hv).ne' (gaussianPDFReal_pos _ _ _ hw).ne',
    log_density hv,log_density hw,delta,logTerm,Real.log_div (by positivity) (by positivity)]
  ring


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
