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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relative entropy and quadratic cost of a constant field observation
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
/-- `charge` is given by `((v:ℝ)-w)^2 / (2*v*w)`. -/
def charge (v w : ℝ≥0) : ℝ := ((v:ℝ)-w)^2 / (2*v*w)

open scoped Classical in
theorem second (v : ℝ≥0) : (∫ x, x^2 ∂field v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

open scoped Classical in
theorem exact_kl (hv : v ≠ 0) (hw : w ≠ 0) :
    klDiv (field v) (field w) =
      ENNReal.ofReal (((v:ℝ)/w-1-Real.log ((v:ℝ)/w))/2) := by
  have hs : Integrable (fun x => x^2) (field v) := (memLp_id_gaussianReal' 2 (by
      simp)).integrable_sq
  have hi := hs.const_mul (delta v w)
  have hh := integrable_const (μ := field v) (logTerm v w)
  have hk : Integrable (llr (field v) (field w)) (field v) :=
    (hi.sub hh).congr (field_llr hv hw).symm
  rw [klDiv_of_ac_of_integrable (field_ac hv hw) hk,
    integral_congr_ae (field_llr hv hw),integral_sub hi hh,integral_const_mul,
    integral_const,second,probReal_univ,probReal_univ,one_smul,add_sub_cancel_right]
  congr 1
  unfold delta logTerm
  have hv' : (v:ℝ) ≠ 0 := by positivity
  have hw' : (w:ℝ) ≠ 0 := by positivity
  field_simp

open scoped Classical in
theorem field_price (hv : v ≠ 0) (hw : w ≠ 0) :
    klDiv (field v) (field w) ≤ ENNReal.ofReal (charge v w) := by
  rw [exact_kl hv hw]
  have h := Real.log_le_sub_one_of_pos (show 0 < (w:ℝ)/v by positivity)
  rw [← inv_div,Real.log_inv,inv_div] at h
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((v:ℝ)/w-1+((w:ℝ)/v-1))/2 := by linarith
    _ = charge v w := by unfold charge;field_simp;ring

open scoped Classical in
theorem process_price (hv : v ≠ 0) (hw : w ≠ 0) (K : Kernel ℝ Y) [IsMarkovKernel K] :
    klDiv ((field v).bind K) ((field w).bind K) ≤ ENNReal.ofReal (charge v w) :=
  (klDiv_comp_right_le _ _ K).trans (field_price hv hw)


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
