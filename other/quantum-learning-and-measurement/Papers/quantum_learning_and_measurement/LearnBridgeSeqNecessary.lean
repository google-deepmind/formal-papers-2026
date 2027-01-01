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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqSession
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqObstruction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The necessity direction via common subsequences and convergence of adaptive transcript laws
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Calibration Spin.Actual

open scoped Classical in
theorem compact (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a) :
    CompactLaws (experiments T M) := by
  intro z
  obtain ⟨φ,hφ,hm⟩ := extract T ha M z
  exact ⟨φ,hφ,fun _ _ _ h => hm.session ha ht h⟩

open scoped Classical in
theorem necessary (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a)
    (h : UniformCalibration (experiments T M)
      (fun x y => Spin.Actual.distance T id (M x) (M y))) :
    Covered (fun x y => Spin.Actual.distance T id (M x) (M y)) := by
  have hd := Spin.Actual.operational.{u} ha ht
  exact (compact ha ht M).necessary h (fun _ _ => hd.symm _ _)
    (fun _ _ _ => hd.triangle _ _ _)


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
