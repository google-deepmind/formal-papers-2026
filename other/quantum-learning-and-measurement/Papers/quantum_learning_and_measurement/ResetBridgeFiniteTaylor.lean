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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Upper Taylor enclosures for the two interrogation lengths
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- `hiK` is given by `0.999999995000000005`. -/
def hiK : ℝ := 0.999999995000000005
/-- `hiK2` is given by `0.999999980000000068`. -/
def hiK2 : ℝ := 0.999999980000000068
/-- `hiS` is given by `0.999999998333333335`. -/
def hiS : ℝ := 0.999999998333333335
/-- `hiS2` is given by `1.999999986666666700`. -/
def hiS2 : ℝ := 1.999999986666666700
/-- `hiD` is given by `0.499999999583333335`. -/
def hiD : ℝ := 0.499999999583333335
/-- `loE` is given by `0.000000004999999995`. -/
def loE : ℝ := 0.000000004999999995

lemma sine_upper {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) :
    Real.sin x ≤ x - x^3/6 + x^5/100 := by
  have hr := (abs_le.mp (Real.sin_bound (x:=x) (by rwa [abs_of_nonneg h]))).2
  rw [abs_of_nonneg h] at hr
  linarith only [hr]

lemma half_square : deficit probe = 2*Real.sin 0.00005^2 := by
  change 1 - Real.cos 0.0001 = _
  rw [show (0.0001:ℝ)=2*0.00005 by norm_num,Real.cos_two_mul']
  linarith only [Real.sin_sq_add_cos_sq 0.00005]

theorem deficit_second : loE ≤ deficit probe ∧ deficit probe / probe.θ^2 ≤ hiD := by
  have hl := (le_div_iff₀ (by norm_num [probe] : (0:ℝ)<probe.θ^2)).mp deficit_bounds.2.1
  refine ⟨(le_trans (by norm_num [loE,loD,probe]) hl), ?_⟩
  rw [div_le_iff₀ (by norm_num [probe] : 0 < probe.θ^2),half_square]
  have hs := sine_upper (show 0 ≤ (0.00005:ℝ) by norm_num) (by norm_num)
  have hp : 0 ≤ Real.sin 0.00005 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [Real.pi_gt_three])).le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [probe,hiD])

theorem cosine_upper : probe.k ≤ hiK ∧ probe.ks 2 ≤ hiK2 := by
  constructor
  · have h := deficit_second.1
    unfold deficit at h
    linarith only [h, show hiK+loE=1 by norm_num [hiK,loE]]
  rw [two,show (0.0002:ℝ)=2*0.0001 by norm_num,Real.cos_two_mul']
  have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.0001)
  unfold hiK2
  linarith only [Real.sin_sq_add_cos_sq 0.0001,pow_le_pow_left₀ (by norm_num) h 2]

theorem sine_upper_bounds : probe.s / probe.θ ≤ hiS ∧
    (1-(probe.ks 2)^2)/probe.θ^2 ≤ hiS2^2 := by
  have hh : 0 < probe.θ := by norm_num [probe]
  constructor
  · rw [div_le_iff₀ hh]
    exact (sine_upper (x:=0.0001) (by norm_num) (by norm_num)).trans (by norm_num [probe,hiS])
  have ht : 1 - (probe.ks 2)^2 = Real.sin 0.0002 ^ 2 := by
    rw [two]
    linarith only [Real.sin_sq_add_cos_sq 0.0002]
  rw [ht, ← div_pow]
  have hp : 0 ≤ Real.sin 0.0002 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [Real.pi_gt_three])).le
  apply pow_le_pow_left₀ (div_nonneg hp hh.le)
  rw [div_le_iff₀ hh]
  exact (sine_upper (x:=0.0002) (by norm_num) (by norm_num)).trans (by norm_num [probe,hiS2])

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
