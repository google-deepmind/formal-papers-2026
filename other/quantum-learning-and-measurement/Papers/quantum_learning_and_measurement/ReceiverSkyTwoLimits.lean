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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTapePhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two exact minimax laws distinguish a linear phase from a general bounded response
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q : ℝ} {N : Submodule ℝ E}

theorem from_conditional (R : Sensor E Bool) {p v : ℝ} (hp : p ≤ v)
    (hl : ∀ x ∈ A, ∀ z ∈ N, v ≤ R.law (x + z) false)
    (hr : ∀ y ∈ B, ∀ z ∈ N, v ≤ R.law (y + z) true) :
    familyGuarantee A B N R p := by
  intro x hx y hy z hz
  linarith only [hp,hl x hx z hz,hr y hy z hz]

theorem two_limits (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (hs : supported A B a b N q) (p : ℝ) :
    ((∃ R, familyGuarantee A B N R p) ↔ p ≤ win (clip ((1-q)*rangeOf a b N))) ∧
    ((∃ (L : Phase E) (M : Readout Bool), familyGuarantee A B N (coherent L M) p) ↔
      p ≤ win ((1-q)*clip (rangeOf a b N))) := by
  constructor
  · constructor
    · rintro ⟨R,h⟩
      exact radial_upper hq ho he N R h
    · intro hp
      obtain ⟨R,hl,hr⟩ := regulated_achieve ho hs
      exact ⟨R,from_conditional _ hp hl hr⟩
  · constructor
    · rintro ⟨L,M,h⟩
      exact linear_upper hq ho he N L M h
    · intro hp
      obtain ⟨L,M,hl,hr⟩ := linear_achieve ho hs
      exact ⟨L,M,from_conditional _ hp hl hr⟩
end

variable {ι : Type*} [Fintype ι] {A B : Set (Tape ι)} {a b : Tape ι}
  {q : ℝ} {N : Submodule ℝ (Tape ι)}

theorem two_receivers (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (hs : supported A B a b N q) (p : ℝ) :
    ((∃ R, familyGuarantee A B N R p) ↔ p ≤ win (clip ((1-q)*rangeOf a b N))) ∧
    ((∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
         familyGuarantee A B N (tideReading hu M) p) ↔
      p ≤ win ((1-q)*clip (rangeOf a b N))) := by
  rw [identical_tests]
  exact two_limits hq ho he hs p

/-- A radius one quarter of the centre separation in each family. -/
theorem quarter_example (he : spansErrors A B a b (1 / 2))
    (hs : supported A B a b N (1 / 2)) (hd : π ≤ rangeOf a b N) (p : ℝ) :
    ((∃ R, familyGuarantee A B N R p) ↔ p ≤ 1) ∧
    ((∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
         familyGuarantee A B N (tideReading hu M) p) ↔
      p ≤ (2+Real.sqrt 2)/4) := by
  have hh := two_receivers (by norm_num) (by norm_num) he hs p
  rw [clip,min_eq_right (by linarith),clip,min_eq_right (by linarith [Real.pi_pos]),
    win,win,Real.sin_pi_div_two,show (1-1/2)*(π/2) = π/4 by ring,Real.sin_pi_div_four,
    show (1+1:ℝ)/2=1 by ring,show (1+Real.sqrt 2/2)/2=(2+Real.sqrt 2)/4 by ring] at hh
  exact hh

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
