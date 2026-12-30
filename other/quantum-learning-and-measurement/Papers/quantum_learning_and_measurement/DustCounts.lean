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

public import Papers.quantum_learning_and_measurement.DustProbability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separate gains, losses and the net change in contact probability
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `newly` is given by `fraction r (meets r \ reference r)`. -/
def newly (r : ℝ) := fraction r (meets r \ reference r)
/-- `missed` is given by `fraction r (reference r \ meets r)`. -/
def missed (r : ℝ) := fraction r (reference r \ meets r)

theorem disk_finite {s : Set ℂ} {r : ℝ} (h : s ⊆ impact r) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono h)

theorem fraction_mono {s t : Set ℂ} {r : ℝ} (h : s ⊆ t) (ht : t ⊆ impact r) :
    fraction r s ≤ fraction r t :=
  div_le_div_of_nonneg_right (measureReal_mono h (disk_finite ht)) measureReal_nonneg

theorem fraction_inter {s t : Set ℂ} {r : ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ⊆ impact r) :
    fraction r (s \ t) = fraction r s - fraction r (t ∩ s) := by
  rw [fraction,fraction,fraction,← sub_div,← measureReal_sdiff inter_subset_right
    (ht.inter hs) (disk_finite h),sdiff_inter_self_eq_sdiff]

theorem count_difference {r : ℝ} (hr : 0 < r) :
    newly r - missed r = fraction r (meets r) - fraction r (reference r) := by
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  rw [newly,missed,fraction_inter (meets_meas r) hm (enclosed r),
    fraction_inter hm (meets_meas r) (reference_inside hr),inter_comm]
  ring

theorem separate_fractions {r : ℝ} (hr : 0 < r) :
    sectorFloor < newly r ∧ sectorFloor < missed r := by
  have h1 : gained r ⊆ meets r \ reference r := by
    intro z hz
    have hc := crossed hr hz
    exact ⟨meets_member.mpr hc.2.1.le,fun h => hc.1.not_ge (reference_member.mp h)⟩
  have h2 : lost r ⊆ reference r \ meets r := by
    intro z hz
    have hc := leaves hr hz
    exact ⟨reference_member.mpr hc.1,fun h => hc.2.not_ge (meets_member.mp h)⟩
  exact ⟨(gained_mass hr).trans_le (fraction_mono h1 (fun _ hz => enclosed _ hz.1)),
    (lost_mass hr).trans_le (fraction_mono h2 (fun _ hz => reference_inside hr hz.1))⟩

theorem contacts {r : ℝ} (hr : 0 < r) :
    fraction r (reference r) = 1/4 ∧
    118/10^37 < newly r ∧ 118/10^37 < missed r ∧
    newly r - missed r = fraction r (meets r) - 1/4 ∧
    307093426926778584899695912/10^95 < newly r - missed r ∧
    newly r - missed r < 307093426926778584899695913/10^95 := by
  obtain ⟨ho,hm⟩ := net_fraction hr
  obtain ⟨h1,h2⟩ := separate_fractions hr
  refine ⟨ho,h1,h2,?_,?_⟩
  · rw [count_difference hr,ho]
  · rw [count_difference hr,ho,hm]
    exact area_difference

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
