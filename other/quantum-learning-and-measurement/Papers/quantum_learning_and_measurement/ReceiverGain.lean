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

public import Papers.quantum_learning_and_measurement.ReceiverDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The physical signal survives rejection of two constant backgrounds
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

theorem sum_int (f : Panel → ℤ) :
    ∑ i, (f (exposures i) : ℝ) = ((template.map f).sum : ℝ) := by
  rw [← Int.cast_sum, sum_exposures]

theorem total_gain (d : Direction) :
    signal (speeds d) strength = spread * d.signal / 200 / size := by
  have hx : ∑ i, ((exposures i).rx : ℝ) = 0 := by rw [sum_int Panel.rx, centeredX, Int.cast_zero]
  have hy : ∑ i, ((exposures i).ry : ℝ) = 0 := by rw [sum_int Panel.ry, centeredY, Int.cast_zero]
  have ht : 200 * ∑ i, ((exposures i).weight : ℝ) = (spread : ℝ) := by
    rw [sum_int Panel.weight]
    exact_mod_cast responseSum
  unfold signal
  simp_rw [matched_gain]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, ← ht]
  ring

/-- `factor` is given by `1 + lossRatios exposureLoss i * strength i ^ 2`. -/
def factor (i : Step) := 1 + lossRatios exposureLoss i * strength i ^ 2

theorem factor_ratio (i : Step) :
    factor i = 1 + ((exposures i).energy : ℝ) / spread := by
  rw [factor,exposureLoss_eq,strength,div_pow,radius_sq,size_sq]
  have hs : 0 < (spread : ℝ) := Nat.cast_pos.mpr spread_pos
  have hc := costRatio_pos
  field_simp

theorem ratios_pos (i : Step) : 0 < lossRatios exposureLoss i :=
  (exposureLoss_eq i).symm ▸ costRatio_pos

theorem norm_bound :
    normalizer (lossRatios exposureLoss) strength ^ 2 ≤ ((201:ℝ)/200)^200 := by
  rw [normalizer_sq ratios_pos]
  have he : ∑ i, factor i = Fintype.card Step * ((201:ℝ)/200) := by
    simp_rw [factor_ratio]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div, sum_int Panel.energy,
      variance, Int.cast_natCast, div_self (Nat.cast_pos.mpr spread_pos).ne',
      Finset.card_univ, show Fintype.card Step = 200 from Fintype.card_fin _]
    norm_num
  have hp (i : Step) : 0 ≤ factor i :=
    add_nonneg zero_le_one (mul_nonneg (ratios_pos i).le (sq_nonneg _))
  exact product_le_mean_pow (by norm_num) hp he

/-- `gain` is given by `spread / 200 / size / normalizer (lossRatios exposureLoss) strength`. -/
def gain : ℝ := spread / 200 / size / normalizer (lossRatios exposureLoss) strength

theorem protected_response (d : Direction) :
    response (speeds d) (lossRatios exposureLoss) strength = gain*d.signal := by
  rw [response,total_gain,gain]
  ring

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
