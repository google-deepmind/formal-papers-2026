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

public import Papers.quantum_learning_and_measurement.DustFieldEnergies
public import Papers.quantum_learning_and_measurement.DustFieldExcursion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All three displacement entries for the same interval and diameter
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

/-- `curve` is given by `panels (grid.map f)`. -/
def curve (f : Row → Point) := panels (grid.map f)

theorem same_exposure : interpolate (curve Row.earth) = earth := by
  rw [curve,template_columns]
  rfl

theorem earth_travel :
    20347409332/10^50 < travel (curve Row.earth) ∧
    travel (curve Row.earth) < 20347409333/10^50 := by
  rw [curve,template_columns]
  exact travel_bounds connected_samples template_size exact_numerator _ _ (by norm_num)
    (by norm_num [tick,numerator]) (by norm_num [tick,numerator])

theorem planet_panels :
    Joined (curve Row.planet) ∧ (curve Row.planet).length = 200 ∧
    weighted (curve Row.planet) = ⟨81388681968451739678200000000000,
        -26310529406571882853120000000000⟩ := by
  unfold Joined
  decide +kernel

theorem planet_travel :
    26729916362/10^50 < travel (curve Row.planet) ∧
    travel (curve Row.planet) < 26729916363/10^50 := by
  obtain ⟨hj,hn,hp⟩ := planet_panels
  exact travel_bounds hj hn hp _ _ (by norm_num) (by norm_num [tick]) (by norm_num [tick])

theorem resolved_panels :
    Joined (curve Row.resolved) ∧ (curve Row.resolved).length = 200 ∧
    weighted (curve Row.resolved) = ⟨-2119042322437577635822600000000000,
        -425180718288691891026960000000000⟩ := by
  unfold Joined
  decide +kernel

theorem resolved_travel :
    67539911576/10^49 < travel (curve Row.resolved) ∧
    travel (curve Row.resolved) < 67539911577/10^49 := by
  obtain ⟨hj,hn,hp⟩ := resolved_panels
  exact travel_bounds hj hn hp _ _ (by norm_num) (by norm_num [tick]) (by norm_num [tick])

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
