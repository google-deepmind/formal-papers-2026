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
public import Papers.quantum_learning_and_measurement.DustFieldScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absolute tides and three changes of source model on the stored grid
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

theorem earth_rms :
    27039283855 / 10^54 < rms Row.earth grid ∧ rms Row.earth grid < 27039283856 / 10^54 :=
  rms_bound earth_energy grid_size (by norm_num) _ _ (by norm_num)
    (by norm_num [conversion]) (by norm_num [conversion])

theorem planet_rms :
    35377577910 / 10^54 < rms Row.planet grid ∧ rms Row.planet grid < 35377577911 / 10^54 :=
  rms_bound planet_energy grid_size (by norm_num) _ _ (by norm_num)
    (by norm_num [conversion]) (by norm_num [conversion])

theorem resolved_rms :
    40246322380 / 10^52 < rms Row.resolved grid ∧ rms Row.resolved grid < 40246322381 / 10^52 :=
  rms_bound resolved_energy grid_size (by norm_num) _ _ (by norm_num)
    (by norm_num [conversion]) (by norm_num [conversion])

theorem orbitDelta_rms :
    90851092581933 / 10^17 < rms Row.orbitDelta grid / rms Row.orbit grid ∧
    rms Row.orbitDelta grid / rms Row.orbit grid < 90851092581934 / 10^17 :=
  relative_bound orbitDelta_energy orbit_energy grid_size (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num) (by norm_num)

theorem coarseDelta_rms :
    1967090655640 / 10^17 < rms Row.coarseDelta grid / rms Row.resolved grid ∧
    rms Row.coarseDelta grid / rms Row.resolved grid < 1967090655641 / 10^17 :=
  relative_bound coarseDelta_energy resolved_energy grid_size (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num) (by norm_num)

theorem forceDelta_rms :
    7144772892473 / 10^16 < rms Row.forceDelta grid / rms Row.resolved grid ∧
    rms Row.forceDelta grid / rms Row.resolved grid < 7144772892474 / 10^16 :=
  relative_bound forceDelta_energy resolved_energy grid_size (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num) (by norm_num)

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
