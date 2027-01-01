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

public import Papers.quantum_learning_and_measurement.ReceiverSkyMassScale
public import Papers.quantum_learning_and_measurement.ReceiverDecisionSI

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An expected count in identical grains for the same supply scenario
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

theorem grain_mass :
    mass = 2000 * π * Grain.diameter^3 / 6 ∧
    353429173528/10^26 < mass ∧ mass < 353429173530/10^26 := by
  unfold mass density Decision.diameter Grain.diameter
  refine ⟨by ring,?_,?_⟩
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]

/-- Mean packet counts in a population of equal-mass pairs. Each packet
yields two fragments under the test rule. Fractions of a count are expectations. -/
theorem lifetime_counts {ι : Type} (s : Finset ι) (c : ι → Cohort)
    {q : ℝ} (hq : Supply q)
    (h : (∑ i ∈ s, (c i).delivered) = q * durationYears * solarKg) :
    let pairs := (∑ i ∈ s, (c i).gross) / (2 * mass)
    85800 * 10^6 < pairs ∧ pairs < 1174 * 10^9 ∧
    171600 * 10^6 < 2*pairs ∧ 2*pairs < 2348 * 10^9 := by
  intro pairs
  obtain ⟨ha,hb,_⟩ := lifetime_grams s c hq h
  obtain ⟨_,hc,hd⟩ := grain_mass
  have hp : 0 < 2*mass := by linarith only [hc]
  have h₁ : 85800 * 10^6 < pairs := (lt_div_iff₀ hp).mpr (by linarith only [ha,hd])
  have h₂ : pairs < 1174 * 10^9 := (div_lt_iff₀ hp).mpr (by linarith only [hb,hc])
  exact ⟨h₁,h₂,by linarith only [h₁],by linarith only [h₂]⟩

theorem solar_counts {ι : Type} (s : Finset ι) (c : ι → Cohort)
    (h : (∑ i ∈ s, (c i).delivered) = solarKg) :
    let grains := (∑ i ∈ s, (c i).gross) / mass
    7268 * 10^6 < grains ∧ grains < 54400 * 10^6 := by
  intro grains
  obtain ⟨ha,hb⟩ := per_sun s c h
  obtain ⟨_,hc,hd⟩ := grain_mass
  have hp : 0 < mass := lt_trans (by norm_num) hc
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith only [ha,hd]),
         (div_lt_iff₀ hp).mpr (by linarith only [hb,hc])⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
