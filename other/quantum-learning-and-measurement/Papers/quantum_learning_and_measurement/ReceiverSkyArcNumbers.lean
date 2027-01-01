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

public import Papers.quantum_learning_and_measurement.ReceiverSkyArcMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Certified probabilities for quarter-radius uncertainty
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `vote3` is given by `p^3+3*p^2*(1-p)`. -/
def vote3 (p : ℝ) := p^3+3*p^2*(1-p)

theorem corrected_value {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    arcValue a = 1/2+(a+a^2)/(4*crest a^3) := by
  obtain ⟨h,_,_⟩ := crest_range ha hu
  rw [arcValue,← ripple_edge a,ripple,crest_sq]
  have hp : 0 < crest a := by linarith
  field_simp
  ring

theorem quarter_cos : 0.70710678118 < splitFactor ∧ splitFactor < 0.70710678119 := by
  have h := split_sq
  have hp : 0 ≤ splitFactor := by unfold splitFactor;positivity
  constructor <;> nlinarith

theorem quarter_peak :
    0.85773087876 < crest splitFactor ∧ crest splitFactor < 0.85773087878 := by
  have h := crest_sq splitFactor
  rw [split_sq] at h
  have hp : 0 ≤ crest splitFactor := Real.sqrt_nonneg _
  constructor <;> nlinarith [quarter_cos.1,quarter_cos.2]

theorem quarter_probabilities :
    let p := (1+splitFactor)/2
    (0.85355339 < p ∧ p < 0.85355340) ∧
    (0.94194173 < vote3 p ∧ vote3 p < 0.94194174) ∧
    (0.97822531 < arcValue splitFactor ∧ arcValue splitFactor < 0.97822532) := by
  intro p
  have h₁ := quarter_cos.1
  have h₂ := quarter_cos.2
  have hp : 0 < crest splitFactor := lt_trans (by norm_num) quarter_peak.1
  have hl := pow_lt_pow_left₀ quarter_peak.1 (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have hh := pow_lt_pow_left₀ quarter_peak.2 hp.le (by decide : (3:ℕ) ≠ 0)
  have hv : vote3 p = 1/2+5/8*splitFactor := by
    unfold vote3 p
    linear_combination -splitFactor / 4 * split_sq
  rw [hv,corrected_value (by linarith : 0 ≤ splitFactor) (by linarith),split_sq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold p;linarith
  · unfold p;linarith
  · linarith
  · linarith
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
    linarith only [hh,h₁]
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    linarith only [hl,h₂]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
