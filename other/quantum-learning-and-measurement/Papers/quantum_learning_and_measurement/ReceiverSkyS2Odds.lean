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

public import Papers.quantum_learning_and_measurement.ReceiverSkyS2Action

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The optimum equal-prior excess for a fixed S2 template
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open Drift

/-- `excess` is given by `odds rawS2 (nuisance m) - 1/2`. -/
def excess (m : Mask) := odds rawS2 (nuisance m) - 1/2

theorem sharp_excess (m : Mask) (b : ℝ) :
    (∃ (u : Drift.Times S2.series → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ nuisance m, 1/2+b ≤ averageSuccess (tideReading hu M) rawS2 x) ↔
    b ≤ excess m := by
  rw [probability,excess]
  constructor <;> intro h <;> linarith only [h]

theorem slight_excess (m : Mask) (h : s2Distance m ≤ π / 2) :
    s2Distance m/2 - (s2Distance m)^3/4 ≤ excess m ∧ excess m ≤ s2Distance m/2 := by
  have hp : 0 ≤ s2Distance m := Metric.infDist_nonneg
  have hx := tangent hp h
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=s2Distance m)) hp
  have he : excess m = (1+Real.sin (s2Distance m))/2 - 1/2 := by
    change (1+Real.sin (min (s2Distance m) (π/2)))/2 - 1/2 = _
    rw [min_eq_left h]
  rw [he]
  exact ⟨by linarith only [hx,hc],by linarith only [Real.sin_le hp]⟩

theorem excessFree :
    44703128/10^15 < excess knownOnly ∧ excess knownOnly < 44703129/10^15 := by
  obtain ⟨ha,hb⟩ := s2Free
  have he := slight_excess knownOnly (by linarith only [hb,Real.pi_gt_three])
  have hu := pow_lt_pow_left₀ hb (lt_trans (by norm_num) ha).le (by decide : (3:ℕ) ≠ 0)
  exact ⟨by linarith only [he.1,ha,hu],by linarith only [he.2,hb]⟩

theorem excessFlat :
    45513945/10^17 < excess Drift.offset ∧ excess Drift.offset < 45513946/10^17 := by
  obtain ⟨ha,hb⟩ := s2Flat
  have he := slight_excess Drift.offset (by linarith only [hb,Real.pi_gt_three])
  have hu := pow_lt_pow_left₀ hb (lt_trans (by norm_num) ha).le (by decide : (3:ℕ) ≠ 0)
  exact ⟨by linarith only [he.1,ha,hu],by linarith only [he.2,hb]⟩

theorem excessLine :
    30161329/10^19 < excess Drift.drift ∧ excess Drift.drift < 30161330/10^19 := by
  obtain ⟨ha,hb⟩ := s2Line
  have he := slight_excess Drift.drift (by linarith only [hb,Real.pi_gt_three])
  have hu := pow_lt_pow_left₀ hb (lt_trans (by norm_num) ha).le (by decide : (3:ℕ) ≠ 0)
  exact ⟨by linarith only [he.1,ha,hu],by linarith only [he.2,hb]⟩

theorem excessCurve :
    16667510/10^21 < excess S2.quadratic ∧ excess S2.quadratic < 16667511/10^21 := by
  obtain ⟨ha,hb⟩ := s2Curve
  have he := slight_excess S2.quadratic (by linarith only [hb,Real.pi_gt_three])
  have hu := pow_lt_pow_left₀ hb (lt_trans (by norm_num) ha).le (by decide : (3:ℕ) ≠ 0)
  exact ⟨by linarith only [he.1,ha,hu],by linarith only [he.2,hb]⟩

theorem strict_losses :
    0 < excess S2.quadratic ∧ excess S2.quadratic < excess Drift.drift ∧
    excess Drift.drift < excess Drift.offset ∧ excess Drift.offset < excess knownOnly ∧
    10181/10^6 < excess Drift.offset / excess knownOnly ∧
    excess Drift.offset / excess knownOnly < 10182/10^6 := by
  have h : 0 < excess knownOnly := lt_trans (by norm_num) excessFree.1
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [excessFree.1,excessFree.2,excessFlat.1,excessFlat.2,
      excessLine.1,excessLine.2,excessCurve.1,excessCurve.2]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
