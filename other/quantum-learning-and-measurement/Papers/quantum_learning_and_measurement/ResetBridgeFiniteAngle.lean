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

public import Papers.quantum_learning_and_measurement.ResetBridgeScaleLate
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trigonometric enclosures at the tested half-separation
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- `probe` has type `Angle` in trigonometric enclosures at the tested half-separation. -/
def probe : Angle := ⟨0.0001, by norm_num, by linarith only [Real.pi_gt_three]⟩

/-- `loK` is given by `0.999999995`. -/
def loK : ℝ := 0.999999995
/-- `loK2` is given by `0.99999998`. -/
def loK2 : ℝ := 0.99999998
/-- `loS` is given by `0.999999998333333333`. -/
def loS : ℝ := 0.999999998333333333
/-- `loS2` is given by `1.999999986666666666`. -/
def loS2 : ℝ := 1.999999986666666666
/-- `loD` is given by `0.499999999583333333`. -/
def loD : ℝ := 0.499999999583333333
/-- `hiE` is given by `0.000000005`. -/
def hiE : ℝ := 0.000000005
/-- `hsq` is given by `0.00000001`. -/
def hsq : ℝ := 0.00000001

lemma square : probe.θ ^ 2 = hsq := by norm_num [probe, hsq]

theorem cosine_bounds : loK ≤ probe.k ∧ probe.k ≤ 1 := by
  refine ⟨?_, Real.cos_le_one _⟩
  change loK ≤ Real.cos 0.0001
  exact le_trans (by norm_num [loK]) Real.one_sub_sq_div_two_le_cos

lemma two : probe.ks 2 = Real.cos 0.0002 := by
  simp only [Angle.ks, probe, Nat.cast_ofNat, capped,
    min_eq_right (by linarith only [Real.pi_gt_three] : 2 * (0.0001 : ℝ) ≤ Real.pi/2)]
  norm_num

theorem cosine2_bounds : loK2 ≤ probe.ks 2 ∧ probe.ks 2 ≤ 1 := by
  rw [two]
  exact ⟨le_trans (by norm_num [loK2]) Real.one_sub_sq_div_two_le_cos, Real.cos_le_one _⟩

theorem sine_ratio_bounds : loS ≤ probe.s / probe.θ ∧ probe.s / probe.θ ≤ 1 := by
  change loS ≤ Real.sin 0.0001 / 0.0001 ∧ Real.sin 0.0001 / 0.0001 ≤ 1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.0001), div_le_iff₀ (by norm_num : (0:ℝ)<0.0001), one_mul]
  exact ⟨le_trans (by norm_num [loS]) (Real.sin_ge_sub_cube (by norm_num)),
      Real.sin_le (by norm_num)⟩

theorem double_sine_bounds :
    loS2^2 ≤ (1-(probe.ks 2)^2)/probe.θ^2 ∧ (1-(probe.ks 2)^2)/probe.θ^2 ≤ 4 := by
  have ht : 1 - (probe.ks 2)^2 = Real.sin 0.0002 ^ 2 := by
    rw [two]
    linarith only [Real.sin_sq_add_cos_sq 0.0002]
  rw [ht, ← div_pow]
  have h : loS2 ≤ Real.sin 0.0002 / probe.θ := by
    rw [le_div_iff₀ (by norm_num [probe] : 0 < probe.θ)]
    exact le_trans (by norm_num [loS2,probe]) (Real.sin_ge_sub_cube (by norm_num))
  have h' : Real.sin 0.0002 / probe.θ ≤ 2 := by
    rw [div_le_iff₀ (by norm_num [probe] : 0 < probe.θ)]
    exact (Real.sin_le (by norm_num)).trans (by norm_num [probe])
  have hz : 0 ≤ loS2 := by norm_num [loS2]
  exact ⟨pow_le_pow_left₀ hz h 2,(pow_le_pow_left₀ (hz.trans h) h' 2).trans_eq (by norm_num)⟩

theorem deficit_bounds : deficit probe ≤ hiE ∧
    loD ≤ deficit probe / probe.θ^2 ∧ deficit probe / probe.θ^2 ≤ 1/2 := by
  have hu : deficit probe ≤ hiE := by
    unfold deficit
    linarith only [cosine_bounds.1,show loK+hiE=1 by norm_num [loK,hiE]]
  have he : deficit probe = 2*Real.sin 0.00005^2 := by
    change 1-Real.cos 0.0001 = _
    rw [show (0.0001:ℝ)=2*0.00005 by norm_num,Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq 0.00005]
  have hs := Real.sin_ge_sub_cube (by norm_num : 0 ≤ (0.00005:ℝ))
  rw [square, le_div_iff₀ (by norm_num [hsq] : 0 < hsq), div_le_iff₀ (by norm_num [hsq] : 0 < hsq)]
  refine ⟨hu, ?_,hu.trans (by norm_num [hiE,hsq])⟩
  rw [he]
  exact (le_trans (by norm_num [loD,hsq]) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hs 2) (by norm_num : (0:ℝ) ≤ 2)))

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
