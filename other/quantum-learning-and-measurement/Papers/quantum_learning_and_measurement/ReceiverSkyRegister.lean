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

public import Papers.quantum_learning_and_measurement.ReceiverSkyDecoder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit three-dimensional encoder and a converse for the captured pair
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow

/-- `orthogonalCode` is given by `encode (pointe i)`. -/
def orthogonalCode (i : Pointer) (_ : Unit) := encode (pointe i)

lemma orthogonal_law (i : Pointer) :
    ∑ k, ‖orthogonalCode i k‖^2 = 1 := by
  simp [orthogonalCode,encoded_unit (pointe_law i)]

lemma identity_register :
    decodeLaw orthogonalCode basis = pointe := by
  funext i j
  simp only [orthogonalCode,decodeLaw,Fintype.sum_unique]
  exact congrFun (encoded_outcome (pointe_law i)) j

theorem exact_register (p : Bool → Pointer → ℝ) :
    Module.finrank ℂ Register = 3 ∧
    (∀ i, ∑ k, ‖orthogonalCode i k‖^2 = 1) ∧ replay p (decodeLaw orthogonalCode basis) := by
  refine ⟨by simp [Register,Pointer,finrank_euclideanSpace],orthogonal_law,?_⟩
  rw [identity_register]
  intro i j
  simp [pointe]

variable {V H A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]

theorem crossing_floor [FiniteDimensional ℂ V] {b r : ℝ} (hb : smallKick b) (hr : 0 < r)
    (last p : ℝ) {u : Pointer → A → V} (hn : ∀ i, ∑ k, ‖u i k‖ ^ 2 = 1)
    {M : Instrument V H Pointer}
    (h : replay (eventRecord r (events last p r b) true) (decodeLaw u M)) :
    3 ≤ Module.finrank ℂ V := by
  obtain ⟨a,b',_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hp := a.trans b'
  rw [orbit_record hb hr last p true,ite_eq_left rfl] at h
  exact memory_floor hn (div_pos a hp) ((div_lt_one hp).mpr b') h

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
