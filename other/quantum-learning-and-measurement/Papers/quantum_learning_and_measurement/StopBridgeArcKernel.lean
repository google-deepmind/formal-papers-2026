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

public import Papers.quantum_learning_and_measurement.StopBridgePoissonJensen

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

/-- `circle` is given by `circleMap 0 1 t`. -/
def circle (t : ℝ) := circleMap 0 1 t
/-- `angles` is given by `volume.restrict (Set.Ioc 0 (2 * π))`. -/
def angles : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

/-- `gap` is given by `1 - cos t`. -/
def gap (t : ℝ) := 1 - cos t
/-- `density` is given by `(2 * π)⁻¹ / gap t`. -/
def density (t : ℝ) := (2 * π)⁻¹ / gap t
/-- `radial` is given by `(2 * π)⁻¹ * ((1 + r) / ((1-r)^2 + 2*r*gap t))`. -/
def radial (r t : ℝ) := (2 * π)⁻¹ * ((1 + r) / ((1-r)^2 + 2*r*gap t))
/-- `band` is given by `0 < r ∧ r < 1`. -/
def band (r : ℝ) := 0 < r ∧ r < 1

theorem circle_exp (t : ℝ) : circle t = Complex.exp (t * Complex.I) := by
  rw [circle,circleMap_zero,Complex.ofReal_one,one_mul]

theorem circle_continuous : Continuous circle := continuous_circleMap _ _

theorem circle_sphere (t : ℝ) : circle t ∈ sphere (0:ℂ) 1 :=
  circleMap_mem_sphere _ zero_le_one _

theorem circle_norm (t : ℝ) : ‖circle t‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using circle_sphere t

theorem circle_re (t : ℝ) : (circle t).re = cos t := by
  rw [circle,circleMap_zero_re,one_mul]

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (cos_le_one _)

theorem density_nonneg (t : ℝ) : 0 ≤ density t :=
  div_nonneg (by positivity) (gap_nonneg _)

theorem radial_nonneg (hr : band r) (t : ℝ) : 0 ≤ radial r t := by
  have hh := gap_nonneg t
  have hp := hr.1
  unfold radial
  positivity

theorem band.ball (hr : band r) : (r:ℂ) ∈ Metric.ball 0 1 := by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  exact hr.2

theorem denominator (t r : ℝ) :
    ‖circle t - r‖ ^ 2 = (1-r)^2 + 2*r*gap t := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,circle_norm,
    Complex.normSq_ofReal,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    circle_re,gap]
  ring

theorem poisson_radial (hr : band r) (t : ℝ) :
    radial r t = ((2*π)⁻¹ / (1-r)) * poissonKernel 0 (r:ℂ) (circle t) := by
  rw [radial,poissonKernel_def,sub_zero,sub_zero,denominator,circle_norm,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,one_pow,show 1-r^2=(1-r)*(1+r) by ring]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hr.2).ne']

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
