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

public import Papers.quantum_learning_and_measurement.DustFieldGridA
public import Papers.quantum_learning_and_measurement.DustFieldGridB
public import Papers.quantum_learning_and_measurement.DustFieldGridC
public import Papers.quantum_learning_and_measurement.DustFieldGridD

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The original receiving template and all seven sums of squares
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

/-- `grid` is given by `gridA ++ gridB ++ gridC ++ gridD`. -/
def grid := gridA ++ gridB ++ gridC ++ gridD

theorem grid_size : grid.length = 401 := by
  simp only [grid,List.length_append,countA,countB,countC,countD]

theorem template_columns : panels (grid.map Row.earth) = template := by decide +kernel

theorem earth_energy :
    sumPower Row.earth grid = 29318027143725152266179990946519620606616987000000000000 :=
        by decide +kernel

theorem planet_energy :
    sumPower Row.planet grid = 50188078053151433109631705486288567600000000000000000000 :=
        by decide +kernel

theorem resolved_energy :
    sumPower Row.resolved grid = 649526352536432644884107121128559036685974000000000000000000 :=
        by decide +kernel

theorem orbit_energy :
    sumPower Row.orbit grid = 29282444569685492185621601043875468008000000000000000000 :=
        by decide +kernel

theorem orbitDelta_energy :
    sumPower Row.orbitDelta grid = 24169498484825411718050140685768000000000000000000 :=
        by decide +kernel

theorem coarseDelta_energy :
    sumPower Row.coarseDelta grid = 251330691776276574532097207458065000000000000000000 :=
        by decide +kernel

theorem forceDelta_energy :
    sumPower Row.forceDelta grid = 331568781438999754951786543588589404000000000000000000 :=
        by decide +kernel

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
