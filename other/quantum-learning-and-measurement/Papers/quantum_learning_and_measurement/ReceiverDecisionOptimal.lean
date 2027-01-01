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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionTide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact minimax probability for either decision with equal prior probabilities
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `averageSuccess` is given by `(R.law x false + R.law (x+e) true)/2`. -/
def averageSuccess (R : Sensor E Bool) (e x : E) := (R.law x false + R.law (x+e) true)/2

/-- `odds` is given by `(1+Real.sin (separation e N))/2`. -/
def odds (e : E) (N : Submodule ℝ E) := (1+Real.sin (separation e N))/2

theorem success_bound (R : Sensor E Bool) (e : E) (N : Submodule ℝ E) {p : ℝ}
    (h : ∀ x ∈ N, p ≤ averageSuccess R e x) : p ≤ odds e N := by
  have a : guarantees R e N (2*p-1) := by
    intro x hx
    have ht := (R.normalized x).2
    rw [Fintype.sum_bool] at ht
    have hp := h x hx
    unfold averageSuccess at hp
    linarith only [hp,ht]
  have hh := (discrimination e N _).mp ⟨_,a⟩
  unfold odds
  linarith only [hh]

variable {ι : Type*} [Fintype ι]

theorem probability (e : Tape ι) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    (∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, p ≤ averageSuccess (tideReading hu M) e x) ↔ p ≤ odds e N := by
  constructor
  · rintro ⟨u,hu,M,h⟩
    exact success_bound _ e N h
  · intro h
    obtain ⟨u,hu,M,hm⟩ := tidal_success e N
    refine ⟨u,hu,M,fun x hx => ?_⟩
    rw [averageSuccess,(hm x hx).1,(hm x hx).2]
    unfold odds at h
    linarith only [h]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
