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

public import Papers.quantum_learning_and_measurement.DustStretch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A smooth quadratic profile on the impact plane
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

/-- `eastLaw` is given by `1 - ε/(4*r^2)*z.re^2`. -/
def eastLaw (r ε : ℝ) (z : ℂ) := 1 - ε/(4*r^2)*z.re^2

theorem east_smooth (r ε : ℝ) : ContDiff ℝ ⊤ (eastLaw r ε) := by
  exact contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.pow 2))

theorem east_integral (r ε : ℝ) : IntegrableOn (eastLaw r ε) (impact r) :=
  (east_smooth r ε).continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem east_permitted (hr : 0 < r) {ε : ℝ} (he : 0 ≤ ε) :
    eastLaw r ε ∈ permitted r (1-ε) 1 := by
  refine ⟨east_integral _ _,?_⟩
  intro z hz
  have hp := (Complex.abs_re_le_norm z).trans (impact_member.mp hz)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at ht
  have hh : ε/(4*r^2)*z.re^2 ≤ ε := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ε/(4*r^2))).trans
    field_simp
    linarith
  exact ⟨sub_le_sub_left hh _,sub_le_self _ (by positivity)⟩

theorem weighted_east (hr : 0 < r) (hs : s ⊆ impact r) (ε : ℝ) :
    weighted r s (eastLaw r ε) =
    fraction r s - (ε/(4*r^2) * (∫ z in s, z.re^2)) / ((2*r)^2*π) := by
  have h₁ := (const_integral r 1).mono_set hs
  have h₂ : IntegrableOn (fun z : ℂ => ε/(4*r^2)*z.re^2) s := by
    have h : Continuous (fun z : ℂ => ε/(4*r^2)*z.re^2) := by fun_prop
    exact (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hs
  unfold weighted eastLaw fraction impact
  rw [integral_sub h₁ h₂,integral_const_mul,setIntegral_const,smul_eq_mul,mul_one,
    disk_area (by positivity),sub_div]

theorem east_change (hr : 0 < r) (hc : IntegrableOn c (impact r)) (ε : ℝ) :
    change r c (eastLaw r ε) = (newly r - missed r) - ε*(stretch-1)/64 := by
  have h := east_integral r ε
  have hp := Real.pi_pos
  unfold change
  rw [split_capture (meets_meas r) (enclosed r) hc h,
    split_capture (show MeasurableSet (reference r) from measurableSet_closedBall)
        (reference_inside hr) hc h,
    weighted_east hr (enclosed r),weighted_east hr (reference_inside hr),
    moment_ellipse hr,moment_east hr,count_difference hr]
  field_simp
  ring

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
