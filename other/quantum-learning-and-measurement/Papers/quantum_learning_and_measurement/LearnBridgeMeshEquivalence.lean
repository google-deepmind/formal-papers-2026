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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshCompact
public import Papers.quantum_learning_and_measurement.LearnBridgeCalibrationClass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The five continuous calibration conditions under operational comparisons
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

variable {e : ℕ → X → ℝ} {m : ℕ}

theorem continuous_control [Nonempty X] {P : Rule.{_, 0} X} (ha : 0 < a) (hT : 0 < T)
    (h : Comparison T M d) (hl : LowerAverages hT M e) (hu : UpperAverages hT M e)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hp : Includes P (binary T M)) (hr : Regular P) :
    (UniformCalibration P d ↔ Covered d) ∧
      (Covered d ↔ CompactMoments ha T M) ∧
      (CompactMoments ha T M ↔ DyadicSmall e) ∧
      (DyadicSmall e ↔ Calibrates (binary T M) d) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := mesh_equivalences ha hT h hl hu
  exact ⟨⟨fun hc => uniform_necessary hc hr hs ht, fun hc => hp.sufficient (h₃.mpr hc)⟩,
    h₁,h₂,(h₂.symm.trans h₁.symm).trans h₃.symm⟩


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
