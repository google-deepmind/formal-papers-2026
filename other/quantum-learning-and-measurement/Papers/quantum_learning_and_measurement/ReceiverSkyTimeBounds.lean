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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTimeDecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A two-sided detector bound from paired clock readings
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `freeSize` is given by `∑ i : Times, pulseScale i.1 * ‖F i‖`. -/
def freeSize (F : Times → ℂ) : ℝ :=
  ∑ i : Times, pulseScale i.1 * ‖F i‖

/-- `adjusted` is given by `Metric.infDist (historyAction F) (constantSky : Set (Tape Times))`. -/
def adjusted (F : Times → ℂ) :=
  Metric.infDist (historyAction F) (constantSky : Set (Tape Times))

/-- `paired` is given by `∑ i : Tick, pulseScale i * ‖F (i,true) - F (i,false)‖`. -/
def paired (F : Times → ℂ) : ℝ :=
  ∑ i : Tick, pulseScale i * ‖F (i,true) - F (i,false)‖

/-- `fit` is given by `∑ i : Tick, pulseScale i * (‖F (i,true)-z‖ + ‖F (i,false)-z‖)`. -/
def fit (F : Times → ℂ) (z : ℂ) : ℝ :=
  ∑ i : Tick, pulseScale i * (‖F (i,true)-z‖ + ‖F (i,false)-z‖)

theorem free_size (F : Times → ℂ) :
    ‖historyAction F‖ = freeSize F := by
  rw [PiLp.norm_eq_of_L1,freeSize]
  apply Finset.sum_congr rfl
  intro i _
  rw [sample_scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (pulse_pos _)]

theorem static_fit (F : Times → ℂ) (z : ℂ) :
    dist (historyAction F) (skyAction z) = fit F z := by
  have hz : skyAction z = historyAction (fun _ => z) := by
    apply PiLp.ext
    intro i
    rfl
  rw [hz,dist_eq_norm,← map_sub,free_size,freeSize,Fintype.sum_prod_type,fit]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,mul_add]
  rfl

/-- Each reflected pair has equal pulse weights. The unknown offset
cancels out of each difference even if the direction changes. -/
theorem paired_bounds (F : Times → ℂ) (z : ℂ) :
    paired F ≤ adjusted F ∧ adjusted F ≤ fit F z := by
  constructor
  · apply (Metric.le_infDist constantSky.nonempty).mpr
    intro g hg
    rw [← constant_range] at hg
    obtain ⟨v,rfl⟩ := hg
    rw [static_fit,paired,fit]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (pulse_pos i).le
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (F (i,true)-v) (F (i,false)-v)
  · rw [← static_fit]
    exact Metric.infDist_le_dist_of_mem (sky_member z)

theorem paired_constant (F : Times → ℂ) (z : ℂ) :
    adjusted (fun i => F i + z) = adjusted F := by
  have hc : (fun i => F i + z) = F + (fun _ => z) := rfl
  have hz : historyAction (fun _ => z) = skyAction z := by
    apply PiLp.ext
    intro i
    rfl
  rw [adjusted,adjusted,hc,map_add,hz]
  apply le_antisymm
  · apply (Metric.le_infDist constantSky.nonempty).mpr
    intro g hg
    have hu := Metric.infDist_le_dist_of_mem
      (x := historyAction F + skyAction z) (constantSky.add_mem hg (sky_member z))
    rwa [dist_add_right] at hu
  · apply (Metric.le_infDist constantSky.nonempty).mpr
    intro g hg
    have hu := Metric.infDist_le_dist_of_mem
      (x := historyAction F) (constantSky.sub_mem hg (sky_member z))
    rwa [dist_eq_norm,sub_sub_eq_add_sub,← dist_eq_norm] at hu

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
