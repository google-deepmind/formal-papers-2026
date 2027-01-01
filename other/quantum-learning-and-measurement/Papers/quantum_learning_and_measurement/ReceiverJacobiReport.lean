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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiVisibility

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A calibrated five-sign readout and its nonzero change of slope
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- `slopeRatio` is given by `total w source / planValue w selected`. -/
def slopeRatio (w : Fit) := total w source / planValue w selected
/-- `info` is given by `slopeRatio w ^ 2 * planValue w selected`. -/
def info (w : Fit) := slopeRatio w ^ 2 * planValue w selected

variable {w : Fit}

theorem slope_band (h : optimal w) :
    1+gainLo < slopeRatio w ∧ slopeRatio w < 1+gainHi :=
  changed_slope h.1 h.2.2 _

theorem slope_pos (h : optimal w) : 0 < total w source := by
  have hs := (slope_band h).1
  rw [slopeRatio,lt_div_iff₀ (selected_pos _)] at hs
  exact lt_trans (mul_pos (by norm_num [gainLo]) (selected_pos _)) hs

theorem original_report (h : optimal w) :
    ∃ f, Survey (prescribed w) common source f (1/planValue w selected) ∧
      Selective f (slopeRatio w) ∧ ∀ d, f d 0 = 0 := by
  have hp : Proper (grouped source) := source_ok.order.symm ▸ selected_proper
  obtain ⟨f,hf,hd⟩ := matched w common hp source_ok.legal (1/planValue w selected) 0
  have hq : (1/planValue w selected)^2 * noise w source + (0:ℝ)^2 =
      1/planValue w selected := by
    rw [fixed_noise]
    have hn := (selected_pos w).ne'
    field_simp
    ring
  rw [hq] at hf
  refine ⟨f,hf,fun d => ?_,fun d => (hd d).1⟩
  have hh := (hd d).2
  rw [offset_only h.1 h.2.1 source_ok.order,← total] at hh
  convert hh using 1
  unfold slopeRatio
  ring

theorem calibrated_report (h : optimal w) :
    ∃ f s, Survey (prescribed w) common source f s ∧
      Selective f 1 ∧ (∀ d, f d 0 = 0) ∧ 0 < s ∧ 1/s = info w := by
  obtain ⟨f,hf,hs,hz⟩ := calibrated h.1 h.2.1 source_ok.order source_ok.legal (slope_pos h) common
  have ht := slope_pos h
  have hn := selected_pos w
  refine ⟨f,_,hf,hs,hz,?_,?_⟩
  · rw [fixed_noise]
    positivity
  · rw [fixed_noise,info,slopeRatio]
    field_simp

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
