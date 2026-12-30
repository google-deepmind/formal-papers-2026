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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionTrain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp decision theorem for the Hamiltonian experiments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type v} [Fintype A]

/-- `possible` in sharp decision theorem for the Hamiltonian experiments. -/
def possible (e : E) (N : Submodule ℝ E) (G : Set (Pair A)) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (r : Run E H f (fun x y => ‖x-y‖)) (M : Instrument H F A), meets (experiment r M) e N G

theorem coherent_enough (e : E) (N : Submodule ℝ E) :
    ∃ (L : Phase E) (r : realized L), Rejects L N ∧ L.eval e = separation e N ∧
      ∀ (B : Type v) [Fintype B] (G : Set (Pair B)), Convex ℝ G → IsClosed G →
      ((possible.{0,v} e N G ↔ ∃ M : Readout B, meets (experiment r (implement M)) e N G) ∧
      (possible.{0,v} e N G ↔
        ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2)) := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  let r := realization L
  refine ⟨L,r,hN,he,?_⟩
  intro B _ G hc hg
  have h := alternatives L hN he hc hg
  have h1 : possible.{0,v} e N G ↔ ∃ M : Readout B, meets (experiment r (implement M)) e N G := by
    constructor
    · rintro ⟨H,F,hH,iH,hF,iF,f,rr,M,hm⟩
      obtain ⟨U,hU⟩ := h.2.mp ⟨_,hm⟩
      exact ⟨U,by unfold meets; rw [observed]; exact hU⟩
    · rintro ⟨M,hm⟩
      exact ⟨Qubit,Qubit,_,_,_,_,_,r,implement M,hm⟩
  refine ⟨h1,h1.trans ?_⟩
  simp only [meets,observed]
  exact h.2.symm.trans h.1

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
