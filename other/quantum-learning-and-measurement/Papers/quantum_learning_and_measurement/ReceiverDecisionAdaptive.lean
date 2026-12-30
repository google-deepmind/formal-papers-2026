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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionKeep
public import Papers.quantum_learning_and_measurement.ReceiverDecisionTide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same optimal schedule with growing quantum memory and intermediate instruments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

universe u v
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type v} [Fintype A]

/-- `adaptive` in the same optimal schedule with growing quantum memory and intermediate
instruments. -/
def adaptive (e : E) (N : Submodule ℝ E) (G : Set (Pair A)) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (r : History E f (fun x y => ‖x-y‖)) (M : Instrument H F A),
    meets (readHistory r M) e N G

theorem records_iff (e : E) (N : Submodule ℝ E) (G : Set (Pair A))
    (hc : Convex ℝ G) (hg : IsClosed G) :
    adaptive.{0,v} e N G ↔ possible.{0,v} e N G := by
  constructor
  · rintro ⟨H,F,hH,iH,hF,iF,f,r,M,hm⟩
    obtain ⟨_,_,_,_,h⟩ := coherent_enough.{v} e N
    exact (h A G hc hg).2.mpr (records_condition r M hc hg hm)
  rintro ⟨H,F,hH,iH,hF,iF,f,r,M,hm⟩
  exact ⟨H,F,hH,iH,hF,iF,f,original_run r,M,hm⟩

variable {ι : Type*} [Fintype ι]

theorem adaptive_schedule (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phaseSum u x = 0) ∧ phaseSum u e = separation e N ∧
      ∀ (B : Type v) [Fintype B] (G : Set (Pair B)), Convex ℝ G → IsClosed G →
        (adaptive.{0,v} e N G ↔ ∃ M : Readout B, meets (tideReading hu M) e N G) ∧
        (adaptive.{0,v} e N G ↔
          ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2) := by
  obtain ⟨u,hu,hn,he,h⟩ := tidal_experiment.{v} e N
  refine ⟨u,hu,hn,he,fun B _ G hc hg => ?_⟩
  rw [records_iff e N G hc hg]
  exact h B G hc hg

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
