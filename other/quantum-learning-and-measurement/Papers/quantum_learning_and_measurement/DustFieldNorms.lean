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
public import Papers.quantum_learning_and_measurement.DustFieldSimpson

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Verification of all 1,203 brackets and their weights
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

theorem earth_radii : checked Row.earth Row.rEarth grid.zipIdx = true := by decide +kernel

theorem earth_limits :
    radiiSum Row.rEarth grid.zipIdx = 324465973718708005873165118832 ∧
    radiiSum (fun e => Row.rEarth e + 1) grid.zipIdx = 324465973718708005873165120032 := by
  decide +kernel

theorem planet_radii : checked Row.planet Row.rPlanet grid.zipIdx = true := by decide +kernel

theorem planet_limits :
    radiiSum Row.rPlanet grid.zipIdx = 424495250099750870409919661957 ∧
    radiiSum (fun e => Row.rPlanet e + 1) grid.zipIdx = 424495250099750870409919663157 := by
  decide +kernel

theorem resolved_radii : checked Row.resolved Row.rResolved grid.zipIdx = true := by decide +kernel

theorem resolved_limits :
    radiiSum Row.rResolved grid.zipIdx = 43508920004293114246807238948353 ∧
    radiiSum (fun e => Row.rResolved e + 1) grid.zipIdx = 43508920004293114246807238949553 := by
  decide +kernel

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
