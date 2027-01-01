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

public import Papers.quantum_learning_and_measurement.StopBridgeSemicircle

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

/-- `diameterSlope` is given by `32*(64-t^2) / ((64+t^2)^2+(16*t)^2)`. -/
def diameterSlope (t : ℝ) := 32*(64-t^2) / ((64+t^2)^2+(16*t)^2)
/-- `arcSlope` is given by `2*sin t / (1+cos t ^ 2)`. -/
def arcSlope (t : ℝ) := 2*sin t / (1+cos t ^ 2)
/-- `lineWeight` is given by `(64-t^2)/(16*t^2)`. -/
def lineWeight (t : ℝ) := (64-t^2)/(16*t^2)

theorem diameter_deriv (t : ℝ) : HasDerivAt diameter (diameterSlope t) t := by
  have hh := ((hasDerivAt_id' t).const_mul 16).div
    (((hasDerivAt_id' t).pow 2).const_add 64) (by simp only [Pi.pow_apply];positivity)
  convert hh.arctan.const_mul 2 using 1 <;> try rfl
  simp only [diameterSlope,Pi.div_apply,Pi.pow_apply]
  field_simp
  ring

theorem arc_deriv (t : ℝ) : HasDerivAt arc (arcSlope t) t := by
  convert (((hasDerivAt_cos t).arctan.const_mul 2).const_sub π) using 1 <;> try rfl
  unfold arcSlope
  ring

theorem diameter_jacobian (t : ℝ) :
    diameterSlope t * density (diameter t) = (2*π)⁻¹ * lineWeight t := by
  rw [diameterSlope,density,gap,lineWeight,diameter,cayley_cos]
  by_cases ht : t = 0
  · simp [ht]
  have hh : 1 - (1 - (16*t/(64+t^2))^2) / (1+(16*t/(64+t^2))^2) =
      2*(16*t)^2 / ((64+t^2)^2+(16*t)^2) := by
    field_simp
    ring
  rw [hh]
  field_simp
  ring

theorem arc_jacobian (t : ℝ) :
    arcSlope t * density (arc t) = (2*π)⁻¹ * sin t := by
  rw [arcSlope,density,gap,arc,cos_pi_sub,cayley_cos,sub_neg_eq_add,
    show 1 + (1-cos t^2)/(1+cos t^2) = 2/(1+cos t^2) by field_simp;ring]
  field_simp

theorem lineWeight_lower (ht : t ∈ Set.Icc (3 : ℝ) 4) : 3/16 ≤ lineWeight t := by
  have hp : 0 < t := by linarith [ht.1]
  rw [lineWeight,le_div_iff₀ (by positivity)]
  nlinarith [ht.2]

theorem lineWeight_upper (t : ℝ) : lineWeight t ≤ 4 / t^2 := by
  rw [lineWeight,← div_div]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
