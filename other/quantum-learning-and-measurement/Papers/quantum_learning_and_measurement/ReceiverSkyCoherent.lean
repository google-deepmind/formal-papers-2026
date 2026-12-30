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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCaptureShare
public import Papers.quantum_learning_and_measurement.DustUniformScale
public import Papers.quantum_learning_and_measurement.DustUniformConstant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Projected tides must be added before computing a change of fate
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory
open QuantumLearning.Tidal.Flow.Timing

/-- Work in a fixed orthonormal encounter plane. The in-plane trace
is a separate term of the background. The two real entries encode the
symmetric, trace-free part of the projected tensor. -/
def traceFreePlane (xx xy yy : ℝ) : ℂ := ⟨(xx-yy)/2,xy⟩

theorem uniform_isotropic (a b c d : ℝ) :
    traceFreePlane a 0 a = 0 ∧
    traceFreePlane (b+a) c (d+a) = traceFreePlane b c d := by
  constructor <;> apply Complex.ext <;> simp [traceFreePlane]

/-- Projecting the Newtonian point-mass tidal tensor on an encounter plane
gives a spin-two complex amplitude. Here μ is GM divided by distance cubed. -/
theorem point_projection (μ x y : ℝ) :
    traceFreePlane (μ*(3*x*x-1)) (μ*(3*x*y)) (μ*(3*y*y-1)) =
      ((3*μ/2 : ℝ) : ℂ) * (⟨x,y⟩ : ℂ)^2 := by
  apply Complex.ext <;> simp [traceFreePlane, pow_two] <;> ring

/-- The line of sight contributes only its projection in the plane. -/
def tideOf (μ : ℝ) (z : ℂ) := ((3*μ/2 : ℝ) : ℂ)*z^2

theorem rotated_pair (μ : ℝ) (z : ℂ) :
    tideOf μ (Complex.I*z) = -tideOf μ z ∧
    tideOf μ z + tideOf μ (Complex.I*z) = 0 ∧
    tideOf μ z + tideOf μ (-z) = 2*tideOf μ z := by
  have h : tideOf μ (Complex.I*z) = -tideOf μ z := by
    rw [tideOf,tideOf,mul_pow,Complex.I_sq]
    ring
  exact ⟨h,by rw [h,add_neg_cancel],by unfold tideOf; ring⟩

/-- For finitely many continuous incident histories, use one common clock
and plane. Directional impulses add coherently even for varying waveforms. -/
theorem linear_shear {ι : Type} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Continuous (F i)) (T : ℝ) :
    shear (fun t => ∑ i ∈ s, F i t) T = ∑ i ∈ s, shear (F i) T := by
  unfold shear
  simp only [Finset.smul_sum]
  exact intervalIntegral.integral_finsetSum
    (f := fun i t => (T-t) • F i t) (fun i hi =>
      ((continuous_const.sub continuous_id).smul (h i hi)).intervalIntegrable _ _)

/-- The gain is computed from the norm of the sum, and includes contributions
with opposing phases. The inequality is for membership in the two actual
crossing sets imposed by the collision rule. -/
theorem superposed_gain {ι : Type} (p : Uniform.Run) (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Continuous (F i))
    (he : p.E = fun t => ∑ i ∈ s, F i t) {r : ℝ} (hr : 0 < r) :
    |Grain.fraction r (gained p r) - ‖∑ i ∈ s, shear (F i) p.T‖/(2*π)| ≤
      7/2*p.ξ^2 := by
  rw [gained,withWave,withoutWave,(timed_record _).1,(timed_record _).1,
    ← linear_shear s F h,← he]
  exact p.angular_bound hr

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
