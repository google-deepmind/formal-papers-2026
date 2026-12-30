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

public import Papers.quantum_learning_and_measurement.DustUniformRay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating the additional area over all directions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

open scoped Real

/-- `radialExcess` is given by `max ((p.along a θ ^ 2)⁻¹ - 1) 0`. -/
def radialExcess (a : Circle) (θ : ℝ) := max ((p.along a θ ^ 2)⁻¹ - 1) 0

theorem ray_section (a : Circle) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (∫ ρ in Ioi (0:ℝ), radial (p.fresh a r) (ρ,θ)) =
      ∫ ρ in Ioc r (r/p.along a θ), ρ := by
  let s := Ioc r (r/p.along a θ)
  have sub : s ⊆ Ioi (0:ℝ) := fun _ ht => hr.trans ht.1
  have he : (∫ ρ in Ioi (0:ℝ), radial (p.fresh a r) (ρ,θ)) =
      ∫ ρ in Ioi (0:ℝ), s.indicator id ρ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    have hh := p.on_ray a r θ hρ
    by_cases hm : ρ ∈ s
    · exact (indicator_of_mem (hh.mpr hm) Prod.fst).trans (indicator_of_mem hm id).symm
    · exact (indicator_of_notMem (mt hh.mp hm) Prod.fst).trans (indicator_of_notMem hm id).symm
  rw [he,setIntegral_indicator (show MeasurableSet s from measurableSet_Ioc),
      inter_eq_self_of_subset_right sub]
  rfl

theorem area_radial (a : Circle) {r : ℝ} (hr : 0 < r) :
    volume.real (p.meets r \ reference r) =
      r^2/2 * ∫ θ in Ioo (-π) π, p.radialExcess a θ := by
  have hm : MeasurableSet (p.meets r \ reference r) :=
    (p.meets_meas r).diff measurableSet_closedBall
  have hp : volume.real (p.fresh a r) = volume.real (p.meets r \ reference r) :=
    (rotation a).measurePreserving.measureReal_preimage hm.nullMeasurableSet
  rw [← hp,radial_area (p.fresh_meas a r) (p.fresh_inside a r),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
    (p.ray_section a hr θ).trans (section_length hr (p.along_pos a θ)))
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
