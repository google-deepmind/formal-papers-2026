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

public import Papers.quantum_learning_and_measurement.ReceiverSkyEstimates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common bound for the exclusive crossings at every receiving date
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow
open QuantumLearning.Receiver.Grain

lemma windowNumbers (o : Orbit) (ho : o.Band) (Q : Uniform.Run)
    (ht : Q.T = finish) (hf : ∀ t, Q.E t = -o.incident t)
    {r : ℝ} (hr : 0 < r) :
    64615/10^40 < uniqueShare (Uniform.window o ho) Q r ∧
      uniqueShare (Uniform.window o ho) Q r < 48337/10^39 :=
  @numbers_at (Uniform.window o ho) Q ht hf (Uniform.ceiling_size o ho)
    (Uniform.sector_limits o ho) r hr

theorem unique_range (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    64615/10^40 < exclusiveRate last p r ∧ exclusiveRate last p r < 48337/10^39 := by
  unfold exclusiveRate Uniform.experiment
  exact windowNumbers (solar (last-finish) p) (in_band (last-finish) p)
    (Uniform.window (solar (last-finish) (p+π/2)) (in_band (last-finish) (p+π/2))) rfl
    (orbit_reversal (last-finish) p) hr

theorem unique_symmetric (last p : ℝ) {r : ℝ} (hr : 0 < r) :
    uniqueShare (Uniform.experiment last (p+π/2)) (Uniform.experiment last p) r =
       exclusiveRate last p r := by
  unfold exclusiveRate
  exact @twin_same (Uniform.experiment last p) (Uniform.experiment last (p+π/2))
    r (opposite_counts last p hr)
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
