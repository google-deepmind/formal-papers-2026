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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRecordGap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The relative reduction in worst-case error exceeds 32.5 percent
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

theorem memory_saves (P : ℂ → ℝ) (p : ℝ) (h : classicalRecord 3 P)
    (hp : separatesArcs splitFactor P p) :
    1-arcValue splitFactor < (1-0.325)*(1-p) := by
  linarith only [record_gap.1 P p h hp,record_gap.2.2.2.2]

theorem measurable_saving :
    ∃ P, hasThreeUses P ∧ unitProbability P ∧
      separatesArcs splitFactor P (arcValue splitFactor) ∧
      (∀ Q p, hasThreeUses Q → unitProbability Q → separatesArcs splitFactor Q p →
        p ≤ arcValue splitFactor) ∧
      (∀ Q p, classicalRecord 3 Q → separatesArcs splitFactor Q p →
        1-arcValue splitFactor < (1-0.325)*(1-p)) := by
  have hh := quarter_cos
  exact ⟨arcP splitFactor,arc_three _,arc_bounded _,record_gap.2.2.2.1,
    fun Q p ht hu hs => (third_phase_optimum (by linarith) (by linarith) p).mp ⟨Q,ht,hu,hs⟩,
    memory_saves⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
