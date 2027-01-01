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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionPulses

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One schedule for every closed convex decision criterion on the tidal pulses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

universe v
variable {ι : Type*} [Fintype ι]

/-- `tideReading` is given by `experiment (quadrupole_train hu) (implement M)`. -/
def tideReading {A : Type v} [Fintype A] {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1)
    (M : Readout A) := experiment (quadrupole_train hu) (implement M)

theorem tidal_experiment (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phaseSum u x = 0) ∧ phaseSum u e = separation e N ∧
      ∀ (A : Type v) [Fintype A] (G : Set (Pair A)), Convex ℝ G → IsClosed G →
      (possible.{0,v} e N G ↔ ∃ M : Readout A, meets (tideReading hu M) e N G) ∧
      (possible.{0,v} e N G ↔
        ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2) := by
  obtain ⟨L,r,hN,he,h⟩ := coherent_enough.{v} e N
  obtain ⟨u,hu,hu'⟩ := decompose_phase L
  refine ⟨u,hu,fun x hx => (hu' x).symm.trans (hN x hx),(hu' e).symm.trans he,?_⟩
  intro A _ G hc hg
  refine ⟨(h A G hc hg).1.trans ?_,(h A G hc hg).2⟩
  have eq (M : Readout A) :
      (experiment r (implement M)).law = (tideReading hu M).law := by
    funext x
    change outcome (implement M) (rotated (L.eval x)) =
      outcome (implement M) (rotated (phaseSum u x))
    rw [hu']
  simp only [meets,eq]

theorem tidal_success (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, (tideReading hu M).law x false = (1+Real.sin (separation e N))/2 ∧
        (tideReading hu M).law (x+e) true = (1+Real.sin (separation e N))/2 := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  obtain ⟨u,hu,hu'⟩ := decompose_phase L
  obtain ⟨hl,hr⟩ := angle_range e N
  obtain ⟨hv,ha⟩ := exact_pair hl hr
  obtain ⟨M,hm⟩ := achieve L hN he _ hv ha.le
  have eq : (tideReading hu M).law = (coherent L M).law := by
    funext x
    change outcome (implement M) (rotated (phaseSum u x)) = prob M (L.eval x)
    rw [implemented,hu']
  refine ⟨u,hu,M,fun x hx => ?_⟩
  rw [eq,show (coherent L M).law x = _ from congrArg Prod.fst (hm x hx),
    show (coherent L M).law (x+e) = _ from congrArg Prod.snd (hm x hx)]
  simp [binary]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
