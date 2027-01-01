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

public import Papers.quantum_learning_and_measurement.DustDiskMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Second moment of every linear component on a uniform disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

/-- `quarter` has type `Circle` in second moment of every linear component on a uniform disk. -/
def quarter : Circle := ⟨Complex.I,by
  change Complex.I ∈ Metric.sphere (0:ℂ) 1
  simp⟩

theorem quarter_integral (r : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in reference r, f (Complex.I*z)) = ∫ z in reference r, f z := by
  let L := rotation quarter
  have h : L ⁻¹' reference r = reference r := by
    ext z
    rw [mem_preimage,reference_member,reference_member,LinearIsometryEquiv.norm_map]
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  have e := setIntegral_map (μ := volume) (g := L) hm hf.aestronglyMeasurable
    L.continuous.aemeasurable
  rw [h,L.measurePreserving.map_eq] at e
  exact e.symm

theorem wedge_sum (z w : ℂ) :
    wedge z w^2 + wedge (Complex.I*z) w^2 = ‖w‖^2*‖z‖^2 := by
  simp [wedge,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem wedge_cont (w : ℂ) : Continuous (fun z => wedge z w^2) := by
  unfold wedge
  fun_prop

theorem wedge_moment (hr : 0 < r) (w : ℂ) :
    (∫ z in reference r, wedge z w ^ 2) = ‖w‖^2*(π*r^4/4) := by
  let f := fun z => wedge z w^2
  have hf : Continuous f := wedge_cont w
  have hk : IsCompact (reference r) := isCompact_closedBall _ _
  have ha := hf.continuousOn.integrableOn_compact (μ := volume) hk
  have hb : IntegrableOn (fun z => f (Complex.I*z)) (reference r) :=
    (hf.comp (continuous_const.mul continuous_id')).continuousOn.integrableOn_compact hk
  have h : (∫ z in reference r, f z + f (Complex.I*z)) =
      ‖w‖^2*(π*r^4/2) := by
    simp_rw [show ∀ z, f z + f (Complex.I*z) = ‖w‖^2*‖z‖^2 from fun z => wedge_sum z w]
    rw [integral_const_mul,moment_disk hr]
  rw [integral_add ha hb,quarter_integral r hf] at h
  change (∫ z in reference r, f z) = _
  linarith only [h]

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
