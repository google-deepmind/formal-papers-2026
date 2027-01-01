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

public import Papers.quantum_learning_and_measurement.ReceiverSkyAttribution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conditional mass among packets that cross on the examined pass
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Of the material that crosses with the wave, the fraction whose
initial positions miss in the control. Every packet has the same incoming
mass. This is a ratio of ensemble means under the stated collision rule. -/
def causedShare (p : Uniform.Run) (r : ℝ) :=
  Grain.fraction r (gained p r) / Grain.fraction r (withWave p r)

/-- Subtract matter displaced out of the crossing set as well. -/
def netShare (p : Uniform.Run) (r : ℝ) :=
  (Grain.fraction r (withWave p r) - Grain.fraction r (withoutWave r)) /
    Grain.fraction r (withWave p r)

theorem share_bounds (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := Uniform.experiment last phase
    1292/10^38 < causedShare p r ∧ causedShare p r < 9668/10^38 ∧
    24831/10^74 < netShare p r ∧ netShare p r < 153724/10^73 ∧
    0 < Grain.fraction r (withWave p r) := by
  intro p
  obtain ⟨h₀,hl,hg,hu,hc,hd,he⟩ := on_pass last phase hr
  have ha : 0 < Grain.fraction r (withWave p r) := by
    change 0 < Grain.fraction r (withWave (Uniform.experiment last phase) r)
    linarith only [hc,hg]
  unfold causedShare netShare
  rw [h₀,lt_div_iff₀ ha,div_lt_iff₀ ha,lt_div_iff₀ ha,div_lt_iff₀ ha]
  unfold p at *
  exact ⟨by linarith only [hl,hg,hc],by linarith only [hu,hg,hc],
    by linarith only [hd,hc],by linarith only [he,hc,hg],ha⟩

/-- Scaling by the mean captured mass gives the same answer as counting
gains directly in the offered population, including zero offered mass. -/
theorem attributed_identity (last phase : ℝ) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    let p := Uniform.experiment last phase
    (M * Grain.fraction r (withWave p r)) * causedShare p r =
      M * Grain.fraction r (gained p r) ∧
    (M * Grain.fraction r (withWave p r)) * netShare p r =
      M * Grain.fraction r (gained p r) - M * Grain.fraction r (lost p r) := by
  intro p
  obtain ⟨h₀,_,_,_,hc,_,_⟩ := on_pass last phase hr
  have hh : 0 < Grain.fraction r (withWave p r) := (share_bounds last phase hr).2.2.2.2
  unfold causedShare netShare
  rw [h₀,← hc]
  constructor
  · field_simp
  · field_simp
    ring

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
