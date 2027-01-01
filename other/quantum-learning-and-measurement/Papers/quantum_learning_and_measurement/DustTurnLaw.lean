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

public import Papers.quantum_learning_and_measurement.DustDirectional

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact directional response and unchanged marginal law on every centered disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

theorem weighted_law (hr : 0 < r) (hs : s ⊆ impact r) (ε : ℝ) (w : ℂ) :
    weighted r s (law r ε w) =
    fraction r s - (ε/(4*r^2) * (∫ z in s, wedge z w^2)) / ((2*r)^2*π) := by
  have h₁ := (const_integral r 1).mono_set hs
  have h₂ : IntegrableOn (fun z : ℂ => ε/(4*r^2)*wedge z w^2) s := by
    have h : Continuous (fun z : ℂ => ε/(4*r^2)*wedge z w^2) :=
      continuous_const.mul (wedge_cont w)
    exact (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hs
  unfold weighted law fraction impact
  rw [integral_sub h₁ h₂,integral_const_mul,setIntegral_const,smul_eq_mul,mul_one,
    disk_area (by positivity),sub_div]

theorem directional_change (hr : 0 < r) (hc : IntegrableOn c (impact r)) (ε : ℝ)
    {w : ℂ} (hw : ‖w‖ = 1) :
    change r c (law r ε w) = (newly r - missed r) - ε*(response w-1)/64 := by
  have h := law_integral r ε w
  have hp := Real.pi_pos
  unfold change
  rw [split_capture (meets_meas r) (enclosed r) hc h,
    split_capture (show MeasurableSet (reference r) from measurableSet_closedBall)
        (reference_inside hr) hc h,
    weighted_law hr (enclosed r),weighted_law hr (reference_inside hr),
    directional_moment hr,wedge_moment hr,hw,count_difference hr]
  field_simp
  ring

theorem turn_law (r ε : ℝ) (w z : ℂ) :
    law r ε (Complex.I*w) (Complex.I*z) = law r ε w z := by
  simp [law,wedge,Complex.conj_I]

theorem same_distribution (R r ε : ℝ) (w : ℂ) :
    Measure.map (law r ε (Complex.I*w)) (volume.restrict (reference R)) =
      Measure.map (law r ε w) (volume.restrict (reference R)) := by
  let L := rotation quarter
  have h : L ⁻¹' reference R = reference R := by
    ext z
    rw [mem_preimage,reference_member,reference_member,LinearIsometryEquiv.norm_map]
  have hm : MeasurableSet (reference R) := measurableSet_closedBall
  have hp : Measure.map L (volume.restrict (reference R)) = volume.restrict (reference R) := by
    conv_rhs => rw [← L.measurePreserving.map_eq]
    rw [Measure.restrict_map L.continuous.measurable hm,h]
  have hc : law r ε (Complex.I*w) ∘ L = law r ε w := funext (turn_law r ε w)
  have hf := (law_smooth r ε (Complex.I*w)).continuous.measurable
  conv_lhs => rw [← hp,Measure.map_map hf L.continuous.measurable,hc]

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
