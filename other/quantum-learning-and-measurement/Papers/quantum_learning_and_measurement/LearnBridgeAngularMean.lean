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

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Papers.quantum_learning_and_measurement.LearnBridgeAngular

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating out the radius of a rectangular Gaussian matrix

The weight of a homogeneous statistic of degree 2t shifts the shape
parameter from the complex dimension m to m+t.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory Module

variable {D F : Type*} [Fintype D] [Nonempty D] {i t : ℕ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Abbreviation for `Directions (Grid D (i+1))`. -/
abbrev CircleGrid (D : Type*) [Fintype D] (i : ℕ) := Directions (Grid D (i+1))

/-- `area` is given by `Fintype.card D * (i+1)`. -/
def area (D : Type*) [Fintype D] (i : ℕ) := Fintype.card D * (i+1)

/-- `surface` is given by `angularLaw (volume : Measure (Grid D (i+1)))`. -/
def surface (D : Type*) [Fintype D] (i : ℕ) : Measure (CircleGrid D i) :=
  angularLaw (volume : Measure (Grid D (i+1)))

instance surface_probability : IsProbabilityMeasure (surface D i) :=
  angular_probability (μ := (volume : Measure (Grid D (i+1))))

theorem area_pos (D : Type*) [Fintype D] [Nonempty D] (i : ℕ) : 0 < area D i := by
  unfold area
  positivity

theorem grid_dimension (D : Type*) [Fintype D] (i : ℕ) :
    Module.finrank ℝ (Grid D (i+1)) = 2 * area D i := by
  unfold area Grid
  rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin]

/-- `coefficient` is given by `Real.Gamma (↑(m+t:ℕ)) / Real.Gamma m`. -/
def coefficient (m t : ℕ) := Real.Gamma (↑(m+t:ℕ)) / Real.Gamma m

theorem coefficient_pos {m : ℕ} (hm : 0 < m) (t : ℕ) : 0 < coefficient m t :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

theorem gamma_weight (D : Type*) [Fintype D] [Nonempty D] (i t : ℕ) :
    (∫ x : Grid D (i+1), Real.exp (-‖x‖^2))⁻¹ *
      (1/2 * Real.Gamma (↑(area D i+t:ℕ))) =
    coefficient (area D i) t *
      ((volume : Measure (Grid D (i+1))).toSphere.real Set.univ)⁻¹ := by
  rw [polar_zero (grid_dimension D i) (area_pos D i) radial_unit, coefficient]
  rw [mul_inv, mul_inv]
  ring

theorem integrate_directions {f : Grid D (i + 1) → F} {g : CircleGrid D i → F}
    {z : CircleGrid D i → ℝ} (hf : Integrable f (ginibre D (i + 1)))
    (hz : ∀ u, 0 < z u)
    (h : ∀ (u : CircleGrid D i) (r : ℝ), 0 < r →
      Real.exp (-r ^ 2) • f (r • u.val) =
        (r ^ (2 * t) * Real.exp (-(z u) * r ^ 2)) • g u) :
    ∫ x, f x ∂ginibre D (i+1) =
      coefficient (area D i) t • ∫ u, (z u)⁻¹ ^ (area D i+t) • g u ∂surface D i := by
  rw [ginibre, integral_tilted]
  simp_rw [div_eq_inv_mul, mul_smul]
  rw [integral_smul, surface, angular_integral, smul_smul]
  rw [ginibre, integrable_tilted_iff (f := fun x : Grid D (i+1) => -‖x‖ ^ 2)
    radial_unit] at hf
  have hh := polar_weight (t := t) (g := g) hf (grid_dimension D i) (area_pos D i) hz
    (by
      intro u r hr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
      exact h u r hr)
  rw [hh, smul_smul, gamma_weight]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
