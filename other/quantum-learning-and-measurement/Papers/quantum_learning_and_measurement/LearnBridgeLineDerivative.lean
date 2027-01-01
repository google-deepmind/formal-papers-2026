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

public import Papers.quantum_learning_and_measurement.LearnBridgeDriveDerivative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The amplitude derivative and its simultaneous slope bound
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

namespace Setting
variable (D : Setting H G) (g : Seed)

variable [FiniteDimensional ℂ H] {A : ℝ}


/-- `velocity` is given by `deriv (fun y => D.out g n y 1) x`. -/
def velocity (n : ℤ) (x : ℝ) :=
  deriv (fun y => D.out g n y 1) x

omit [FiniteDimensional ℂ H] in
theorem has_velocity (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y => D.out g n y 1) (D.velocity g n x) x := by
  refine (show DifferentiableAt ℝ (fun y => D.out g n y 1) x from ?_).hasDerivAt
  let L := (ContinuousLinearMap.apply ℂ H D.input).restrictScalars ℝ
  exact L.differentiableAt.comp x ((D.driven g n).differentiable zero_le_one x)

omit [FiniteDimensional ℂ H] in
theorem velocity_measurable (n : ℤ) (x : ℝ) :
    StronglyMeasurable (fun g => D.velocity g n x) :=
  stronglyMeasurable_of_tendsto (𝓝[>] (0:ℝ))
    (f := fun t g => t⁻¹ • (D.out g n (x+t) 1 - D.out g n x 1))
    (fun _ => ((D.out_measurable n _).sub (D.out_measurable n _)).const_smul _)
    (tendsto_pi_nhds.mpr fun g => (D.has_velocity g n x).tendsto_slope_zero_right)

theorem velocity_bound (n : ℤ) (hx : 0 ≤ x) (ha : x ≤ A) :
    ‖D.velocity g n x‖ ≤ D.slope g n A := by
  have hs : Continuous (fun t : ℝ => D.slope g n (A+t)) := by
    unfold slope
    fun_prop
  have ht : Tendsto (fun t => D.slope g n (A+t)) (𝓝[>] (0:ℝ)) (𝓝 (D.slope g n A)) := by
    simpa using (hs.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  refine le_of_tendsto_of_tendsto (D.has_velocity g n x).tendsto_slope_zero_right.norm ht ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  have hp : 0 < t := h
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have hh := D.difference g n hx (le_add_of_nonneg_right hp.le)
    (add_le_add ha (le_refl t))
  rw [add_sub_cancel_left] at hh
  exact (inv_mul_le_iff₀ hp).mpr hh


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
