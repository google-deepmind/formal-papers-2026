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

public import Papers.quantum_learning_and_measurement.ReceiverSkyDirection
public import Papers.quantum_learning_and_measurement.ReceiverSkyLaunch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One bit of direction attains the full optimum for two Earth positions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory QuantumLearning.Tidal.Flow

/-- `tag` is given by `direction (Uniform.experiment last p) (Uniform.experiment last (p+π/2))`.
-/
def tag (last p : ℝ) :=
  direction (Uniform.experiment last p) (Uniform.experiment last (p+π/2))

/-- `bestGuess` is given by `(1 + exclusiveRate last p r / arrivals last p r)/2`. -/
def bestGuess (last p r : ℝ) :=
  (1 + exclusiveRate last p r / arrivals last p r)/2

theorem orbit_direction {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) :
    let S := events last p r b
    let v := arrivals last p r
    (∀ a : ℝ, a ≠ 0 → ∀ z : ℂ, a • z ∈ tag last p ↔ z ∈ tag last p) ∧
    MeasurableSet (tag last p) ∧
    accuracy r v (S true) (S false) (tag last p) = bestGuess last p r ∧
    (∀ D : Set ℂ, MeasurableSet D →
      accuracy r v (S true) (S false) D ≤ bestGuess last p r) ∧
    25845/10^39 < 2*bestGuess last p r-1 ∧
      2*bestGuess last p r-1 < 19335/10^38 := by
  intro S v
  obtain ⟨hs,hsr⟩ := orbit_meas hb last p r true
  obtain ⟨ht,htr⟩ := orbit_meas hb last p r false
  have hv : Grain.fraction r (S false) = v := event_mass hb hr last p false
  have hw : Grain.fraction r (S true \ S false) = exclusiveRate last p r :=
    unique_mass hb hr last p true
  obtain ⟨a,b',_,hl,hh⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hp : 0 < v := a.trans b'
  have hm : MeasurableSet (tag last p) := direction_meas _ _
  have htwin := orbit_sets hb last p r
  have h1 : S true \ S false ⊆ tag last p := by
    unfold S
    rw [htwin.1,htwin.2]
    exact direction_contains _ _ r
  have h2 : S false \ S true ⊆ (tag last p)ᶜ := by
    unfold S
    rw [htwin.1,htwin.2]
    exact direction_avoids _ _ r
  refine ⟨fun _ ha => direction_line _ _ ha, hm,
    decision_exact hs ht hm hsr htr hv hw hp h1 h2,
    fun _ hD => decision_ceiling hs ht hD hsr htr hv hw hp,?_⟩
  have e : 2*bestGuess last p r-1 = exclusiveRate last p r/arrivals last p r := by
    unfold bestGuess
    ring
  rw [e]
  exact ⟨hl,hh⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
