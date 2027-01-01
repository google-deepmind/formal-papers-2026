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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffSeparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Beating a fair guess is equivalent to strict separation, whether or not the sign is known
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `Better` is given by `∃ p : ℝ, 1/2 < p ∧ ∃ R, apparatus.{0} R ∧ ∀ e ∈ tube δ, ∀ x ∈ sky m, p ≤
success R e x`. -/
def Better (m : Mask) (δ : ℝ) (success : Sensor (Tape Grid) Bool → Tape Grid → Tape Grid → ℝ) :=
  ∃ p : ℝ, 1/2 < p ∧ ∃ R, apparatus.{0} R ∧ ∀ e ∈ tube δ, ∀ x ∈ sky m, p ≤ success R e x

/-- `Identify` is given by `0 < Family.least (tube δ) (sky m)`. -/
def Identify (m : Mask) (δ : ℝ) := 0 < Family.least (tube δ) (sky m)

theorem exact_test (m : Mask) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 2) :
    (Better m δ averageSuccess ↔ Identify m δ) ∧
    (Better m δ randomSign ↔ Identify m δ) ∧ (Better m δ eitherSign ↔ Identify m δ) := by
  have hs := disk_nonempty hd
  have ha := disk_small m hu
  have hm := Family.minimax hs (disk_convex δ) ha
  have h₁ : Identify m δ → 0 < Real.sin (Family.least (tube δ) (sky m)) := by
    intro h
    obtain ⟨x,hx⟩ := hs
    exact Real.sin_pos_of_pos_of_lt_pi h
      (lt_of_le_of_lt ((Family.lower (sky m) hx).trans (ha x hx)) (by linarith only [Real.pi_pos]))
  have h₀ (hn : ¬ Identify m δ) : Family.least (tube δ) (sky m) = 0 :=
    le_antisymm (le_of_not_gt hn) Metric.infDist_nonneg
  by_cases h : Identify m δ
  · have a : 1/2 < Family.value (tube δ) (sky m) := by
      unfold Family.value
      linarith only [h₁ h]
    have b : 1/2 < Family.hidden (tube δ) (sky m) := by
      unfold Family.hidden
      linarith only [sq_pos_of_pos (h₁ h)]
    exact ⟨iff_of_true ⟨_,a,(hm _).1.mpr le_rfl⟩ h,
      iff_of_true ⟨_,b,(hm _).2.1.mpr le_rfl⟩ h,iff_of_true ⟨_,b,(hm _).2.2.mpr le_rfl⟩ h⟩
  · have a : Family.value (tube δ) (sky m) = 1/2 := by simp [Family.value,h₀ h]
    have b : Family.hidden (tube δ) (sky m) = 1/2 := by simp [Family.hidden,h₀ h]
    refine ⟨iff_of_false ?_ h,iff_of_false ?_ h,iff_of_false ?_ h⟩
    · rintro ⟨p,hp,hh⟩
      exact hp.not_ge (((hm p).1.mp hh).trans_eq a)
    · rintro ⟨p,hp,hh⟩
      exact hp.not_ge (((hm p).2.1.mp hh).trans_eq b)
    · rintro ⟨p,hp,hh⟩
      exact hp.not_ge (((hm p).2.2.mp hh).trans_eq b)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
