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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionInteraction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bound on the mean separation permits unbounded mean absolute energy
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- With probability p the pair is far out on a principal axis. Otherwise
its separation is zero. Even the expectation of |H| is unbounded. -/
theorem mean_is_insufficient {μ b : ℝ} (hm : 0 < μ) (hb : 0 < b)
    {E : ℂ} (he : E ≠ 0) (K : ℝ) :
    ∃ p : ℝ, p ∈ Ioo (0:ℝ) 1 ∧ ∃ x : ℂ, b < ‖x‖ ∧
      p*‖x‖ + (1-p)*‖(0:ℂ)‖ = b ∧
      K < p*|energy μ x E| + (1-p)*|energy μ 0 E| := by
  have hn := norm_pos_iff.mpr he
  let c := μ*b/2*‖E‖
  have hc : 0 < c := by unfold c; positivity
  let R := max b (K/c) + 1
  have hR : b < R := by linarith only [le_max_left b (K/c)]
  have hK : K < R*c := (div_lt_iff₀ hc).mp (by linarith only [le_max_right b (K/c)])
  have hr := hb.trans hR
  obtain ⟨u,hu,h⟩ := aligned E
  refine ⟨b/R,⟨div_pos hb hr,(div_lt_one hr).mpr hR⟩,R • u,?_,?_,?_⟩
  · rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,div_mul_cancel₀ _ hr.ne',
      norm_zero,mul_zero,add_zero]
  have hz : energy μ 0 E = 0 := by simp [energy,quadrupole,projection]
  rw [hz,abs_zero,mul_zero,add_zero,h,abs_neg,abs_of_nonneg (by positivity)]
  refine hK.trans_eq ?_
  unfold c
  field_simp

theorem particle_mass :
    353425/10^20 < mass ∧ mass < 353435/10^20 ∧
    397605/10^32 < inertia ∧ inertia < 397615/10^32 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold mass density diameter
    linarith only [Real.pi_gt_d20]
  · unfold mass density diameter
    linarith only [Real.pi_lt_d20]
  · linarith only [moments.2.1]
  · linarith only [moments.2.2]

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
