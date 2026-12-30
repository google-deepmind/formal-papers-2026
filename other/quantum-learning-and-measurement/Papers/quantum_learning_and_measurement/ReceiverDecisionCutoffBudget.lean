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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffTube

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The whole uncertainty set lies within the range of the two projections
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem duration_sum : (∑ i : Grid, size i) = 1200 * unitAction := by
  have h : (∑ i : Grid, ((fine.get i).w:ℝ)) = 1200 := by
    have hs : (∑ i : Grid, (fine.get i).w) = 1200 := by
      rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
      exact durations.1
    exact_mod_cast hs
  simp only [size,← Finset.mul_sum,h,mul_comm]

theorem small_error {x : Tape Grid} {δ : ℝ} (hx : x ∈ tube δ) :
    ‖x-finput‖ ≤ δ*‖finput‖ := by
  rw [PiLp.norm_eq_of_L1]
  simp only [PiLp.sub_apply]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (tube_mem _ _).mp hx i)
  refine le_trans h ?_
  rw [← Finset.sum_mul,duration_sum,finput,init_norm _ unit_pos.le,mean]
  exact (by ring : 1200*unitAction * (δ*(base fine/1200)) = δ*(unitAction*base fine)).le

theorem disk_small (m : Mask) {δ : ℝ} (hd : δ ≤ 2) : Family.Small (tube δ) (sky m) := by
  intro x hx
  have h := Metric.infDist_le_dist_of_mem (x:=x) (show (0 : Tape Grid) ∈ (sky m : Set _) from
    (sky m).zero_mem)
  rw [dist_zero_right] at h
  have ht := norm_le_norm_sub_add x finput
  have hu := mul_le_mul_of_nonneg_right hd (norm_nonneg finput)
  linarith only [h,ht,small_error hx,hu,record_norm.2,Real.pi_gt_d2]

theorem masked {m : Mask} {a b : ℕ} (hs : Thresholds m a b)
    {δ : ℝ} (hd : cutoff b ≤ δ) : Family.least (tube δ) (sky m) = 0 := by
  obtain ⟨z,hz⟩ := hs.2
  have hx : tape m z ∈ tube δ := by
    rw [tube_mem]
    intro i
    rw [norm_sub_rev,error]
    apply mul_le_mul_of_nonneg_left _ (unit_pos.le.trans (weight _))
    exact (hz _ (List.get_mem _ _)).trans (mul_le_mul_of_nonneg_right hd mean_pos.le)
  have h := Family.lower (sky m) hx
  have hm : tape m z ∈ (sky m : Set _) := ⟨z,rfl⟩
  rw [Metric.infDist_zero_of_mem hm] at h
  exact le_antisymm h Metric.infDist_nonneg

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
