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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyReceiver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two exact minimax probabilities for convex waveform uncertainty
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {ι : Type*} [Fintype ι] {S : Set (Tape ι)} {N : Submodule ℝ (Tape ι)}

/-- `value` is given by `(1+Real.sin (least S N))/2`. -/
def value (S : Set (Tape ι)) (N : Submodule ℝ (Tape ι)) :=
  (1+Real.sin (least S N))/2
/-- `hidden` is given by `(1+Real.sin (least S N)^2)/2`. -/
def hidden (S : Set (Tape ι)) (N : Submodule ℝ (Tape ι)) :=
  (1+Real.sin (least S N)^2)/2

theorem minimax (hs : S.Nonempty) (hc : Convex ℝ S) (hb : Small S N) (p : ℝ) :
    ((∃ R, apparatus.{0} R ∧ ∀ e ∈ S, ∀ x ∈ N, p ≤ averageSuccess R e x) ↔ p ≤ value S N) ∧
    ((∃ R, apparatus.{0} R ∧ ∀ e ∈ S, ∀ x ∈ N, p ≤ randomSign R e x) ↔ p ≤ hidden S N) ∧
    ((∃ R, apparatus.{0} R ∧ ∀ e ∈ S, ∀ x ∈ N, p ≤ eitherSign R e x) ↔ p ≤ hidden S N) := by
  obtain ⟨u,hu,_,ha⟩ := robust hc hb
  have h (R : Sensor (Tape ι) Bool) (hr : ∀ e ∈ S, ∀ x ∈ N, p ≤ eitherSign R e x) :
      ∀ e ∈ S, ∀ x ∈ N, p ≤ randomSign R e x :=
    fun e he x hx => (hr e he x hx).trans (either_le _ _ _)
  have g (hp : p ≤ hidden S N) : ∀ e ∈ S, ∀ x ∈ N, p ≤ eitherSign (tideReading hu dark) e x :=
    fun e he x hx => hp.trans (ha e he x hx).2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨R,_,hh⟩
    exact calibrated_upper hs hb R hh
  · intro hp
    exact ⟨_,prescribed hu (tilted _),fun e he x hx => hp.trans (ha e he x hx).1⟩
  · rintro ⟨R,hr,hh⟩
    exact uncalibrated_upper hs hb hr hh
  · intro hp
    exact ⟨_,prescribed hu dark,h _ (g hp)⟩
  · rintro ⟨R,hr,hh⟩
    exact uncalibrated_upper hs hb hr (h R hh)
  · intro hp
    exact ⟨_,prescribed hu dark,g hp⟩

end QuantumLearning.Receiver.Decision.Family


end

end Papers.quantum_learning_and_measurement
