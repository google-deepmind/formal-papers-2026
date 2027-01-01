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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionPhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Guaranteed probability above a fair guess for one exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem near_linear {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1 / 10 ^ 30) :
    x/2 - 1/10^90 < (1+Real.sin x)/2 - 1/2 ∧
    (1+Real.sin x)/2 - 1/2 ≤ x/2 := by
  have hp := tangent h (by linarith only [hu,Real.pi_gt_d2])
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=x)) h
  have hb := pow_le_pow_left₀ h hu 3
  exact ⟨by linarith only [hp,hl,hb], by linarith only [Real.sin_le h]⟩

theorem known_excess :
    25486293423215541/10^48 < odds earth ⊥ - 1/2 ∧
    odds earth ⊥ - 1/2 < 25486293423215542/10^48 := by
  unfold odds
  rw [earth_angles.1]
  obtain ⟨a,b⟩ := earth_free
  obtain ⟨x,y⟩ := near_linear (norm_nonneg earth) (by linarith only [b])
  exact ⟨by linarith only [a,x],by linarith only [b,y]⟩

theorem fitted_excess :
    14474804311/10^44 < odds earth offsetSpace - 1/2 ∧
    odds earth offsetSpace - 1/2 < 14474804331/10^44 := by
  unfold odds
  rw [earth_angles.2]
  obtain ⟨a,b⟩ := earth_fitted
  obtain ⟨x,y⟩ := near_linear (show 0 ≤ Metric.infDist earth (offsetSpace : Set _)
    from Metric.infDist_nonneg) (by linarith only [b])
  exact ⟨by linarith only [a,x],by linarith only [b,y]⟩

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
