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

public import Papers.quantum_learning_and_measurement.ReceiverStrengths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Applying first-order optimality when the maximizing strengths change
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase Filter Topology

/-- `driveAt` is given by `responseAt w d (exposures i)`. -/
def driveAt (w : Fit) (d : Direction) (i : Step) := responseAt w d (exposures i)

/-- `changeAt` is given by `t⁻¹ * (demand (moveFit w d t) i - demand w i)`. -/
def changeAt (w : Fit) (d : Direction) (t : ℝ) (i : Step) :=
  t⁻¹ * (demand (moveFit w d t) i - demand w i)

variable {w : Fit} {b : Step → ℝ} {d : Direction}

theorem change_limit (hw : Window protectedFit.center protectedRadius w)
    (hd : d.signal = 0) (i : Step) :
    Tendsto (fun t => changeAt w d t i) (𝓝[≠] 0) (𝓝 (driveAt w d i)) := by
  have h := (panel_variation (guard_nonzero hw i) hd).tendsto_slope_zero
  simpa only [zero_add,move_zero,smul_eq_mul] using! h

theorem signal_limit (hw : Window protectedFit.center protectedRadius w)
    (hd : d.signal = 0) {t : ℕ → ℝ} {a : ℕ → Step → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] 0)) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => signal (changeAt w d (t n)) (a n)) atTop (𝓝 (signal (driveAt w d) b)) := by
  unfold signal
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((change_limit hw hd i).comp ht).mul (((continuous_apply i).tendsto b).comp ha)

theorem nonneg_change (hm : ∀ v, fullSlope w ≤ fullSlope v) {t : ℝ} (ht : 0 < t)
    (ha : Maximizes (moveFit w d t) b) : 0 ≤ signal (changeAt w d t) b := by
  have hc := ((response_le_full w ha.1).trans (hm _)).trans_eq ha.2.symm
  have hs := (div_le_div_iff_of_pos_right (normalizer_pos ratios_pos b)).mp hc
  have he : signal (changeAt w d t) b =
      t⁻¹ * (signal (demand (moveFit w d t)) b - signal (demand w) b) := by
    simp only [signal,changeAt,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
  exact he.symm ▸ mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr hs)

theorem nonneg_rate (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) (hb : Maximizes w b)
    (hd : d.signal = 0) : 0 ≤ signal (driveAt w d) b := by
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ht : ∀ n, 0 < t n := fun n => by unfold t; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => moveFit w d (t n)) atTop (𝓝 w) := by
    have h := ((continuous_move w d).tendsto 0).comp ht₀
    rw [move_zero] at h
    exact h
  obtain ⟨φ,a,hφ,ha,ht'⟩ := hb.subsequence hw hv
  have hz : Tendsto (t ∘ φ) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀.comp hφ.tendsto_atTop,
      Eventually.of_forall fun n => (ht (φ n)).ne'⟩
  exact ge_of_tendsto' (signal_limit hw hd hz ht') (fun n => nonneg_change hm (ht (φ n)) (ha n))

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
