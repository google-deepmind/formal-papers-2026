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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single schedule robust to a convex set of possible incident signals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {ι : Type*} [Fintype ι] {S : Set (Tape ι)} {N : Submodule ℝ (Tape ι)}

theorem at_phase {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) (x : Tape ι) :
    (tideReading hu M).law x = prob M (phaseSum u x) := by
  change outcome (implement M) (rotated (phaseSum u x)) = _
  rw [implemented]

theorem robust (hc : Convex ℝ S) (hb : Small S N) :
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, phaseSum u x = 0) ∧
      ∀ e ∈ S, ∀ x ∈ N,
        (1+Real.sin (least S N))/2 ≤ averageSuccess (tideReading hu (tilted (least S N))) e x ∧
        (1+Real.sin (least S N)^2)/2 ≤ eitherSign (tideReading hu dark) e x := by
  obtain ⟨L,hL,h⟩ := phase_family N hc
  obtain ⟨u,hu,he⟩ := decompose_phase L
  refine ⟨u,hu,fun x hx => (he x).symm.trans (hL x hx),fun e hs x hx => ?_⟩
  have ht := phase_interval hL hb h hs
  have hp : 0 ≤ least S N := Metric.infDist_nonneg
  constructor
  · rw [averageSuccess,at_phase,at_phase,← he,← he,map_add,hL x hx,zero_add,null]
    linarith only [hit hp ht.1 ht.2]
  · have h0 : (tideReading hu dark).law x false = 1 := by
      rw [at_phase,← he,hL x hx]
      simp [prob,dark,intensity]
    unfold eitherSign averageSuccess
    rw [h0,dark_reading,dark_reading,← he,← he,map_add,map_add,map_neg,
      hL x hx,zero_add,zero_add,Real.sin_neg,neg_sq,min_self]
    linarith only [rise hp ht.1 ht.2]

end QuantumLearning.Receiver.Decision.Family


end

end Papers.quantum_learning_and_measurement
