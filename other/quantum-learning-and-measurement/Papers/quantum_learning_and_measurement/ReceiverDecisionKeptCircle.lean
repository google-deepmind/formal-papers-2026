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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionKeptLottery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unknown phase at a specified receiving date with intermediate measurements
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open QuantumLearning.Receiver.Grain

/-- `guaranteed` is given by `{b : ℝ | ∃ R : Sensor (Tape Times) Bool, Kept R ∧ ∀ p, ∀ x ∈
constantSky, b ≤ averageSuccess R (received last p) x - 1/2}`. -/
def guaranteed (last : ℝ) := {b : ℝ | ∃ R : Sensor (Tape Times) Bool, Kept R ∧
  ∀ p, ∀ x ∈ constantSky, b ≤ averageSuccess R (received last p) x - 1/2}

theorem no_phase_choice (last : ℝ) (b : ℝ) (h : b ∈ guaranteed last) :
    2*b ≤ Real.sin (separation (circular 0) constantSky)^2 := by
  obtain ⟨R,hR,hb⟩ := h
  have h' := (all_dates R b last).mp hb
  have hp : ∀ x ∈ constantSky, b+1/2 ≤ randomSign R (circular 0) x := by
    intro x hx
    have h₁ := h' 0 x hx
    have h₂ := h' (0+π) x hx
    rw [antipodal] at h₂
    unfold randomSign
    linarith only [h₁,h₂]
  have he := kept_upper hR hp
  unfold signOdds at he
  linarith only [he]

theorem circle_at_date (last : ℝ) :
    secured ∈ guaranteed last ∧
    50001/10^73 ≤ sSup (guaranteed last) ∧ sSup (guaranteed last) < 5195/10^72 ∧
    (9625/10000)*sSup (guaranteed last) < secured := by
  have hw : secured ∈ guaranteed last := by
    obtain ⟨R,hr,h⟩ := secured_in
    exact ⟨R,include_lab hr,(all_dates R secured last).mpr h⟩
  have hb : ∀ b ∈ guaranteed last, b ≤ (10193/10^38)^2/2 := by
    intro b h
    obtain ⟨hn,hp⟩ := angle_range (circular 0) constantSky
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hp,Real.pi_pos])
    have hu := pow_le_pow_left₀ hs ((Real.sin_le hn).trans opposition_bound) 2
    linarith only [hu,no_phase_choice last b h]
  have hc := csSup_le ⟨_,hw⟩ hb
  refine ⟨hw,le_csSup ⟨_,hb⟩ hw,?_,?_⟩
  · linarith only [hc]
  · unfold secured
    linarith only [hc]

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
