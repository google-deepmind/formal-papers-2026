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

public import Papers.quantum_learning_and_measurement.LearnBridgeLaw
public import Papers.quantum_learning_and_measurement.LearnBridgeForms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact matrix expectation of the covariant estimator
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {i t : ℕ} {Q ρ : Mat D} {v : Vec D}

theorem first_as_integral (t : ℕ) (hρ : Mixed ρ) (Q : Mat D) :
    mass Q (∫ H, H ∂reportLaw t ρ) = angularFirst t Q ρ := by
  rw [mass_comm, ← mass_integral (reportLaw_int (f := fun H => H) t hρ continuous_id)]
  simp_rw [mass_comm _ Q]
  have hf : Continuous (mass Q) := (Lower.pairL Q).continuous
  rw [reportLaw_integral t hρ hf]
  simp_rw [smul_eq_mul, mul_comm (angularWeight _ _ _ _)]
  rfl

theorem mean_self (t : ℕ) (hρ : Mixed ρ) :
    IsSelfAdjoint (∫ H, H ∂reportLaw t ρ) := by
  let L : Mat D →L[ℝ] Mat D := (starL' ℝ).toContinuousLinearMap
  have he : ∀ i (u : CircleGrid D i), L (angularReport t i u) = angularReport t i u :=
    fun i u => (angularReport_self t i u).star_eq
  change L (∫ H, H ∂reportLaw t ρ) = _
  rw [← L.integral_comp_comm (reportLaw_int (f := fun H => H) t hρ continuous_id),
    reportLaw_integral t hρ L.continuous, reportLaw_integral (f := fun H => H) t hρ continuous_id]
  simp only [he]

theorem expected_report (ht : 0 < t) (hρ : Mixed ρ) :
    (∫ H, H ∂reportLaw t ρ) = (t:ℝ) • ρ := by
  let H := (∫ X, X ∂reportLaw t ρ) - (t:ℝ) • ρ
  have hh : IsSelfAdjoint H :=
    (mean_self _ hρ).sub (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hρ.1.isSelfAdjoint)
  have he (v : Vec D) (hv : ‖v‖ = 1) : |mass (ray v) H| ≤ 0 * mass (ray v) ρ := by
    rw [mass_comm, show H = _ from rfl, mass_sub, mass_smul, mass_comm ρ,
      mass_comm _ (ray v), first_as_integral t hρ, unbiased_angle ht hρ hv, sub_self,
      abs_zero, zero_mul]
  have hm := interval_rays hh hρ.1.isSelfAdjoint he
  rw [zero_smul, neg_zero] at hm
  exact sub_eq_zero.mp (le_antisymm hm.2 hm.1)

/-- `unitEstimator` is given by `(t:ℝ)⁻¹ • H`. -/
def unitEstimator (t : ℕ) (H : Mat D) := (t:ℝ)⁻¹ • H

omit [Nonempty D] in
theorem unitEstimator_formula (t i : ℕ) (u : CircleGrid D i) :
    unitEstimator t (angularReport t i u) =
      (t:ℝ)⁻¹ • ((t + (Fintype.card D:ℝ) * (i+1)) • gram u.val -
        ((i:ℝ)+1) • (1: Mat D)) := by
  unfold unitEstimator angularReport corrected area
  push_cast
  rw [add_comm (t:ℝ)]

theorem unitEstimator_unbiased (ht : 0 < t) (hρ : Mixed ρ) :
    (∫ H, unitEstimator t H ∂reportLaw t ρ) = ρ := by
  unfold unitEstimator
  rw [integral_smul, expected_report ht hρ, inv_smul_smul₀ (by positivity)]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
