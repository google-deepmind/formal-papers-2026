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

public import Papers.quantum_learning_and_measurement.ReceiverSkySufficient
public import Papers.quantum_learning_and_measurement.ReceiverSkyTagLaw
public import Papers.quantum_learning_and_measurement.ReceiverSkyOrbitBit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The conditional area experiment and its exact three-outcome reduction at every epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory QuantumLearning.Tidal.Flow

/-- `observableLabels` is given by `conditionalLabels r (S i) (mark S)`. -/
def observableLabels (r : ℝ) (S : Bool → Set ℂ) (i : Bool) :=
  conditionalLabels r (S i) (mark S)

theorem record_distribution {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) :
    let S := events last p r b
    (∀ j, MeasurableSet (mark S ⁻¹' {j})) ∧
    observableLabels r S = eventRecord r S true ∧
    observableLabels r S = symbol (exclusiveRate last p r / arrivals last p r) := by
  intro S
  have hs := orbit_meas hb last p r
  obtain ⟨a,b',_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have he : observableLabels r S = symbol (exclusiveRate last p r / arrivals last p r) :=
    funext (mark_law hs (event_mass hb hr last p) (unique_mass hb hr last p) (a.trans b'))
  refine ⟨mark_meas (fun i => (hs i).1),?_,he⟩
  rw [he]
  exact (orbit_record hb hr last p true).symm

theorem every_label_readout {A : Type*} [Fintype A] {b r : ℝ} (hb : smallKick b)
    (hr : 0 < r) (last p : ℝ) {f : ℂ → A} (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) :
    let S := events last p r b
    ∃ k : Pointer → A → ℝ, (∀ j, Law (k j)) ∧
      ∀ i a, ∑ j, observableLabels r S i j * k j a = conditionalLabels r (S i) f a := by
  intro S
  have hs := orbit_meas hb last p r
  have hv := event_mass hb hr last p
  have hw := unique_mass hb hr last p
  obtain ⟨x,y,_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have he := (record_distribution hb hr last p).2.2
  refine ⟨recoverLabels r S f,recovery_law hs hv hw x y hf,?_⟩
  unfold S
  rw [he]
  exact label_recovery hs hv hw x y hf

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
