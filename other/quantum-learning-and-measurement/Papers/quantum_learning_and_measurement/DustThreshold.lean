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

public import Papers.quantum_learning_and_measurement.DustAttain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# How uniform must the effect of a contact be to fix the sign of capture?
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

/-- `tolerance` is given by `(newly r - missed r)/newly r`. -/
def tolerance (r : ℝ) := (newly r - missed r)/newly r

theorem counts_sign (hr : 0 < r) : 0 < missed r ∧ 0 < newly r ∧ missed r < newly r := by
  obtain ⟨_,hl,hu,_⟩ := impact_result hr
  have hp : 0 < missed r := lt_trans (by norm_num) hl
  exact ⟨hp,hp.trans hu,hu⟩

theorem tolerance_digits (hr : 0 < r) :
    tolerance r ∈ Ioo (14224353158/10^44) (14224353159/10^44) := by
  obtain ⟨_,hl,hc,hu,_,ha,hb⟩ := impact_result hr
  have hp := (counts_sign hr).2.1
  unfold tolerance
  constructor
  · rw [lt_div_iff₀ hp]
    linarith only [hu,ha]
  · rw [div_lt_iff₀ hp]
    linarith only [hl,hc,hb]

theorem positive_for_all (hr : 0 < r) (hc : IntegrableOn c (impact r))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ d ∈ permitted r (1-ε) 1, 0 < change r c d) ↔ ε < tolerance r := by
  have hm := (extrema hr hc (show 1-ε ≤ 1 by linarith)).1
  have hp := (counts_sign hr).2.1
  unfold tolerance
  rw [lt_div_iff₀ hp]
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := hm.1
    have hf' := h f hf
    linarith only [hf',he]
  · intro he d hd
    have h := hm.2 (show change r c d ∈ change r c '' permitted r (1-ε) 1 from ⟨d,hd,rfl⟩)
    linarith only [h,he]

theorem reversal (hr : 0 < r) (hc : IntegrableOn c (impact r))
    {ε : ℝ} (hε : tolerance r < ε) : change r c (radialLaw r (1-ε) 1) < 0 := by
  have hp := (counts_sign hr).2.1
  rw [radial_value hr hc]
  rw [tolerance,div_lt_iff₀ hp] at hε
  linarith

theorem opposite_predictions (hr : 0 < r) :
    let ε : ℝ := 2/10^34
    ∃ d₁ d₂, d₁ ∈ permitted r (1-ε) 1 ∧ d₂ ∈ permitted r (1-ε) 1 ∧
      0 < change r (fun _ => 0) d₁ ∧ change r (fun _ => 0) d₂ < 0 := by
  intro ε
  have hp : 0 ≤ ε := by unfold ε; positivity
  have h₁ : 1-ε ≤ 1 := by linarith
  have h₂ : tolerance r < ε := (tolerance_digits hr).2.trans (by unfold ε; norm_num)
  have hc := const_integral r 0
  refine ⟨fun _ => 1,radialLaw r (1-ε) 1,?_,?_,?_,reversal hr hc h₂⟩
  · exact ⟨const_integral r 1,fun _ _ => right_mem_Icc.mpr h₁⟩
  · refine ⟨radial_integral _ _ _,?_⟩
    intro z _
    rcases radial_choice r (1-ε) 1 z with h|h
    · rw [h]; exact left_mem_Icc.mpr h₁
    · rw [h]; exact right_mem_Icc.mpr h₁
  · rw [constant_difference hr hc,one_mul]
    exact sub_pos.mpr (counts_sign hr).2.2

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
