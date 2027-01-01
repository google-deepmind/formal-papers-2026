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

public import Papers.quantum_learning_and_measurement.KerrReciprocalRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separating the potential correction from the binding energy
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

theorem amp_nonneg (y : ℝ) : 0 ≤ amp y := Real.sqrt_nonneg _

theorem split_amp {z h : ℝ} (hz : z ∈ Icc 0 0.005) (hh : h ∈ Icc 0 0.18) :
    approxRoot 0.25 z - 0.51*h ≤ amp (z-h) ∧
    amp (z-h) ≤ approxRoot 0.4 z - 0.428*h ∧ amp (z-h) ≤ 2 := by
  obtain ⟨hl,hu⟩ := infall_root (y:=z-h) (by linarith only [hz.1,hh.2])
    (by linarith only [hz.2,hh.1])
  unfold approxRoot at *
  have ha := mul_le_mul_of_nonneg_right hz.2 hh.1
  have hb := mul_nonneg hz.1 hh.1
  have hc := mul_le_mul_of_nonneg_right hh.2 hh.1
  have hd := pow_le_pow_left₀ hz.1 hz.2 2
  refine ⟨?_,?_,?_⟩
  · linarith only [hl,ha,sq_nonneg h,hh.1]
  · linarith only [hu,hb,hc]
  · linarith only [hu,hb,hc,hh.1,hz.2,hd]

theorem tail_ratio {r g : ℝ} (hr : r ∈ Icc 1.7 3800) (hg : g ∈ Icc 0.45 0.491) :
    g / r^2 ∈ Icc 0 0.18 := by
  have ha := pow_le_pow_left₀ (by norm_num) hr.1 2
  have hp : 0 < r^2 := by linarith only [ha]
  refine ⟨div_nonneg (by linarith only [hg.1]) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hg.2,ha]

theorem amplified {r z g d : ℝ} (hr : r ∈ Icc 1.7 3800) (hz : z ∈ Icc 0 0.005)
    (hg : g ∈ Icc 0.45 0.491) (hd : d ∈ Icc 0 0.00003) :
    approxRoot 0.25 z - 0.26/r^2 ≤ (1+d/r^2)*amp (z-g/r^2) ∧
    (1+d/r^2)*amp (z-g/r^2) ≤ approxRoot 0.4 z - 0.18/r^2 := by
  have hp : 0 < r := by linarith only [hr.1]
  have h₀ := div_nonneg hd.1 (sq_nonneg r)
  obtain ⟨hl,hu,hb⟩ := split_amp hz (tail_ratio hr hg)
  have hl' : 0.51*(g/r^2) ≤ 0.26/r^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hg.2]) (sq_nonneg _)
  have hu' : d/r^2*2 + 0.18/r^2 ≤ 0.428*(g/r^2) := by
    rw [div_mul_eq_mul_div,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hg.1,hd.2]) (sq_nonneg _)
  constructor
  · linarith only [hl,hl',mul_nonneg h₀ (amp_nonneg (z-g/r^2))]
  · linarith only [hu,hu',mul_le_mul_of_nonneg_left hb h₀]

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
