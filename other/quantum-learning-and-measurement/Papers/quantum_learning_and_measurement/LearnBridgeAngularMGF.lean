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

public import Papers.quantum_learning_and_measurement.LearnBridgeAngularStatistic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact Born probabilities and centered exponential estimates

Integrals are over the compact unit sphere with its uniform law.
The outcome density is positive and its total mass across all integer
layers is one on each input state.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {i t : ℕ} {s : ℝ} {Q ρ : Mat D} {v : Vec D}

omit [Nonempty D] in
theorem mass_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Mat D} (hf : Integrable F μ) (X : Mat D) :
    ∫ y, mass (F y) X ∂μ = mass (∫ y, F y ∂μ) X := by
  simp_rw [mass_comm _ X]
  exact (Lower.pairL X).integral_comp_comm hf

theorem angularWeight_sum (ht : 0 < t) (hρ : Mixed ρ) :
    ∑ i ∈ range t, ∫ u, angularWeight t i ρ u ∂surface D i = 1 := by
  have h (i : ℕ) : (∫ u, angularWeight t i ρ u ∂surface D i) =
      mass (shell D t i) (copies t ρ) := by
    unfold angularWeight
    rw [mass_integral (compact_int (directionDensity_continuous D t i)), directions_total]
  simp_rw [h]
  exact shell_weights ht hρ

theorem angular_factor_integral (t i : ℕ) (ρ : Mat D) (hv : ‖v‖ = 1) (hs : s ≤ 1 / 4) :
    ∫ u, angularFactor t i (ray v) s u * angularWeight t i ρ u ∂surface D i =
      (1 - s)⁻¹ ^ (i+1) *
        mass (shell D t i * copies t (turn (ray v) (Complex.ofReal ((1-s)⁻¹)))) (copies t ρ) := by
  have hf : Continuous (fun u => angularFactor t i (ray v) s u • directionDensity t i u) :=
    (angularFactor_continuous t i (ray_projection hv) hs).smul
    (directionDensity_continuous D t i)
  simp_rw [angularWeight, ← mass_smul]
  rw [mass_integral (compact_int hf)]
  unfold angularFactor
  rw [directional_law t i hv hs]

theorem angular_exp_integrable (t i : ℕ) (Q ρ : Mat D) (s : ℝ) :
    Integrable (fun u => Real.exp (s * angularScore t i Q ρ u) * angularWeight t i ρ u)
      (surface D i) :=
  compact_int (((continuous_const (y := s)).mul (angularScore_continuous t i Q ρ)).rexp.mul
    (angularWeight_continuous t i ρ))

theorem angular_shell_mgf (t i : ℕ) (hρ : Mixed ρ) (hv : ‖v‖ = 1) (hs : s ≤ 1 / 4) :
    ∫ u, Real.exp (s * angularScore t i (ray v) ρ u) * angularWeight t i ρ u ∂surface D i ≤
      shellMoment (ray v) ρ t i s := by
  let c := Real.exp (-s * ↑(i+1:ℕ)) * Real.exp (-s * t * mass (ray v) ρ)
  have hq := ray_projection hv
  have htr : Matrix.trace (ray v) = 1 := by rw [ray_trace, hv, Complex.ofReal_one, one_pow]
  calc
    _ ≤ ∫ u, c * angularFactor t i (ray v) s u * angularWeight t i ρ u ∂surface D i := by
      apply integral_mono (angular_exp_integrable _ _ _ _ _) (compact_int
        (((continuous_const (y := c)).mul (angularFactor_continuous t i hq hs)).mul
          (angularWeight_continuous t i ρ)))
      exact fun u => mul_le_mul_of_nonneg_right (angular_jensen _ _ hq htr hs u)
        (angularWeight_nonneg _ _ hρ _)
    _ = _ := by
      simp_rw [mul_assoc c]
      rw [integral_const_mul, angular_factor_integral t i ρ hv hs, shellMoment, offset]
      unfold c
      ring

/-- `angularMGF` is given by `∑ i ∈ range t, ∫ u, Real.exp (s * angularScore t i Q ρ u) *
angularWeight t i ρ u ∂surface D i`. -/
def angularMGF (t : ℕ) (Q ρ : Mat D) (s : ℝ) :=
  ∑ i ∈ range t, ∫ u, Real.exp (s * angularScore t i Q ρ u) * angularWeight t i ρ u ∂surface D i

theorem angular_mgf (ht : 0 < t) (hρ : Mixed ρ) (hv : ‖v‖ = 1) (hs : |s| ≤ 1 / 4) :
    angularMGF t (ray v) ρ s ≤
      Real.exp (16 * s^2 * (Real.sqrt t + t * mass (ray v) ρ)) :=
  (sum_le_sum fun i _ => angular_shell_mgf _ i hρ hv (abs_le.mp hs).2).trans
    (combined_moment ht hρ (ray_projection hv) hs)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
