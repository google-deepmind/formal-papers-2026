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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleSine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds on the two polarizations in the fixed sky direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

theorem twice_sine (t : ℝ) : Real.cos t = 1-2*Real.sin (t/2)^2 := by
  have h := Real.cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith only [h,Real.sin_sq_add_cos_sq (t/2)]

theorem declination_cos : 8745515/10^7 ≤ Real.cos south ∧
    Real.cos south ≤ 8745724/10^7 := by
  obtain ⟨a,b⟩ := southHalf_range
  rw [twice_sine]
  exact ⟨by linarith only [pow_le_pow_left₀ (le_trans (by norm_num) a) b 2],
    by linarith only [pow_le_pow_left₀ (by norm_num) a 2]⟩

theorem node_loss : 19548993/10^10 ≤ 1-Real.cos offset ∧
    1-Real.cos offset ≤ 1954900/10^9 := by
  obtain ⟨a,b⟩ := nodeHalf_range
  rw [twice_sine]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) a 2],
    by linarith only [pow_le_pow_left₀ (le_trans (by norm_num) a) b 2]⟩

theorem negative_aspect :
    977162/10^7 ≤ -aspect ∧ -aspect ≤ 977169/10^7 := by
  have he : -aspect = Real.sin (south-obliquity) +
      Real.cos south * Real.sin obliquity * (1-Real.cos offset) := by
    rw [aspect,Real.sin_sub,ascension_identity,Real.sin_neg,Real.cos_neg]
    ring
  obtain ⟨s,t⟩ := inclination_range
  obtain ⟨a,b⟩ := declination_cos
  obtain ⟨c,d⟩ := tilt_range
  obtain ⟨e,f⟩ := node_loss
  have hb := le_trans (by norm_num : (0:ℝ) ≤ 8745515/10^7) a
  have hc := le_trans (by norm_num : (0:ℝ) ≤ 3975674719/10^10) c
  have hd := le_trans (by norm_num : (0:ℝ) ≤ 19548993/10^10) e
  have hl := mul_le_mul (mul_le_mul a c (by norm_num) hb) e (by norm_num) (mul_nonneg hb hc)
  have hu := mul_le_mul (mul_le_mul b d hc (by norm_num)) f hd (by norm_num)
  rw [he]
  exact ⟨by linarith only [s,hl],by linarith only [t,hu]⟩

/-- `major` is given by `1+aspect^2`. -/
def major : ℝ := 1+aspect^2
/-- `minor` is given by `-(2*aspect)`. -/
def minor : ℝ := -(2*aspect)

theorem axis_limits :
    10095484/10^7 ≤ major ∧ major ≤ 10095487/10^7 ∧
    1954324/10^7 ≤ minor ∧ minor ≤ 1954338/10^7 := by
  obtain ⟨h,g⟩ := negative_aspect
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have h2 := pow_le_pow_left₀ (le_trans (by norm_num) h) g 2
  unfold major minor
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
