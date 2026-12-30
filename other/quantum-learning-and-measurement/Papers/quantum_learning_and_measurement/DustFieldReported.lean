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

public import Papers.quantum_learning_and_measurement.DustFieldComparisons
public import Papers.quantum_learning_and_measurement.DustFieldIntegrals
public import Papers.quantum_learning_and_measurement.DustFieldGridMotion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The nine displayed entries and the changes of attribution, sampling and forces
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

/-- The value rounds to n units of 10⁻ᵏ. Neither endpoint is a tie. -/
def displays (x : ℝ) (n k : ℕ) :=
  ((n:ℝ)-1/2)/10^k < x ∧ x < ((n:ℝ)+1/2)/10^k

lemma enclosed {x a b : ℝ} {n k : ℕ} (h : a < x ∧ x < b)
    (hl : ((n : ℝ) - 1 / 2) / 10 ^ k < a) (hu : b < ((n : ℝ) + 1 / 2) / 10 ^ k) : displays x n k :=
  ⟨hl.trans h.1,h.2.trans hu⟩

/-- Equal-weight RMS, Simpson integral of the magnitude and first-order
motion from the piecewise quadratic interpolation, all in SI units. -/
theorem satellite_table :
    displays (rms Row.earth grid) 270 46 ∧
    displays (simpson Row.earth grid) 270 41 ∧
    displays (travel (curve Row.earth)) 203 42 ∧
    displays (rms Row.planet grid) 354 46 ∧
    displays (simpson Row.planet grid) 354 41 ∧
    displays (travel (curve Row.planet)) 267 42 ∧
    displays (rms Row.resolved grid) 402 44 ∧
    displays (simpson Row.resolved grid) 363 39 ∧
    displays (travel (curve Row.resolved)) 675 41 :=
  ⟨enclosed earth_rms (by norm_num) (by norm_num),
   enclosed earth_simpson (by norm_num) (by norm_num),
   enclosed earth_travel (by norm_num) (by norm_num),
   enclosed planet_rms (by norm_num) (by norm_num),
   enclosed planet_simpson (by norm_num) (by norm_num),
   enclosed planet_travel (by norm_num) (by norm_num),
   enclosed resolved_rms (by norm_num) (by norm_num),
   enclosed resolved_simpson (by norm_num) (by norm_num),
   enclosed resolved_travel (by norm_num) (by norm_num)⟩

theorem source_variations :
    displays (rms Row.orbitDelta grid / rms Row.orbit grid) 91 5 ∧
    displays (rms Row.coarseDelta grid / rms Row.resolved grid) 197 7 ∧
    displays (rms Row.forceDelta grid / rms Row.resolved grid) 714 6 :=
  ⟨enclosed orbitDelta_rms (by norm_num) (by norm_num),
   enclosed coarseDelta_rms (by norm_num) (by norm_num),
   enclosed forceDelta_rms (by norm_num) (by norm_num)⟩

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
