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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFraction
public import Papers.quantum_learning_and_measurement.ReceiverSkyEvent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Distribution of the record on pairs crossing the model horizon
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow

theorem event_mass {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) (i : Bool) :
    Grain.fraction r (events last p r b i) = arrivals last p r := by
  rw [events,crossing_record _ hb]
  cases i
  · exact opposite_counts last p hr
  rfl

theorem unique_mass {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) (i : Bool) :
    Grain.fraction r (events last p r b i \ events last p r b (!i)) = exclusiveRate last p r := by
  rw [events,events,crossing_record _ hb,crossing_record _ hb]
  cases i
  · exact unique_symmetric last p hr
  rfl

theorem orbit_record {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    (incoming : Bool) :
    eventRecord r (events last p r b) incoming =
      symbol (if incoming then exclusiveRate last p r / arrivals last p r
        else exclusiveRate last p r) :=
  event_law (event_mass hb hr last p) (unique_mass hb hr last p) incoming

theorem orbit_count {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) (n : ℕ) :
    let S := events last p r b
    bitInfo (fun xs : Fin n → Bool => ∏ k, crossingOnly r S true (xs k))
      (fun xs : Fin n → Bool => ∏ k, crossingOnly r S false (xs k)) = 0 :=
  no_count_bits (event_mass hb hr last p) n
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
