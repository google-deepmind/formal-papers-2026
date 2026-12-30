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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCoherent
public import Papers.quantum_learning_and_measurement.ReceiverSkyMassScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A constant projected external tide and its two rates of capture
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory
open QuantumLearning.Tidal.Flow.Timing

theorem static_shear (C : ℂ) (T : ℝ) :
    shear (fun _ => C) T = (T^2/2) • C := by
  rw [shear,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => T) (g := fun x => x) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,sub_zero,smul_eq_mul]
  congr 1
  ring

theorem static_energy (C : ℂ) (T : ℝ) :
    energy (fun _ => C) T = (T^2*‖C‖)^2/12 := by
  rw [energy,← Uniform.Run.kernel]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [impulse,intervalIntegral.integral_const,sub_zero,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,mul_pow]

/-- `staticRun` has type `Uniform.Run` in A constant projected external tide and its two rates of
capture. -/
def staticRun (C : ℂ) {T : ℝ} (ht : 0 ≤ T) (h : T ^ 2 * ‖C‖ ≤ 1 / 4) : Uniform.Run :=
  ⟨fun _ => C,T,‖C‖,⟨ht,norm_nonneg _,continuous_const,fun _ _ => le_rfl,
        h.trans_lt (by norm_num)⟩,h⟩

/-- Exact control and error bounds on the gained mass fraction and
the signed increase among all offered pairs. The same counted crossing
sets are used for both estimates. -/
theorem static_capture (C : ℂ) {T : ℝ} (ht : 0 ≤ T) (h : T ^ 2 * ‖C‖ ≤ 1 / 4)
    {r : ℝ} (hr : 0 < r) :
    let p := staticRun C ht h
    let x := T^2*‖C‖
    Grain.fraction r (withoutWave r) = 1/4 ∧
    |Grain.fraction r (gained p r) - x/(4*π)| ≤ 7/2*x^2 ∧
    |Grain.fraction r (withWave p r) - 1/4 - x^2/24| ≤ 4*x^3 := by
  intro p x
  have hq := (on_pass 0 0 hr).1
  refine ⟨hq,?_,?_⟩
  · rw [gained,withWave,withoutWave,(timed_record _).1,(timed_record _).1]
    have hg := p.angular_bound hr
    have hm : p.magnitude = x/2 := by
      change ‖shear (fun _ => C) T‖ = _
      rw [static_shear,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      unfold x
      ring
    rw [hm,show x/2/(2*π) = x/(4*π) by ring] at hg
    exact hg
  · have hg := p.count_error hr
    have he : energy p.E p.T = x^2/12 := static_energy C T
    rw [p.count_difference hr,he,show x^2/12/2 = x^2/24 by ring] at hg
    rw [← hq,withWave,withoutWave,(timed_record _).1,(timed_record _).1]
    exact hg

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
