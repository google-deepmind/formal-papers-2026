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

public import Papers.quantum_learning_and_measurement.ReceiverSkyMassHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A conditional scale per solar mass and for one explicitly specified supply history
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Kilograms used for the numerical solar mass conversion. -/
def solarKg : ℝ := 198847 * 10^25

/-- Nominal duration of the received history in Julian years. The
choice of age and the steady state interpretation are external inputs. -/
def durationYears : ℝ := 4540000000 - flight/31557600

/-- This range is an adopted flow scenario in solar masses per year. -/
def Supply (q : ℝ) := q ∈ Icc (52/10^10:ℝ) (95/10^10)

/-- Milligrams of newly delivered material per nominal solar mass
of original material captured in the specified collision model. -/
theorem per_sun {ι : Type} (s : Finset ι) (c : ι → Cohort)
    (h : (∑ i ∈ s, (c i).delivered) = solarKg) :
    25.69 < 10^6 * (∑ i ∈ s, (c i).gross) ∧
    10^6 * (∑ i ∈ s, (c i).gross) < 192.25 := by
  obtain ⟨a,b,_⟩ := history_mass s c
  rw [h,solarKg] at a b
  constructor <;> linarith only [a,b]

/-- An all-flow scenario over a nominal 4.54 billion years, counting the
part already propagated. Only completed trials are assigned to the supply.
No observational conclusion about the history is assumed. -/
theorem lifetime_grams {ι : Type} (s : Finset ι) (c : ι → Cohort)
    {q : ℝ} (hq : Supply q)
    (h : (∑ i ∈ s, (c i).delivered) = q * durationYears * solarKg) :
    let added := 1000 * ∑ i ∈ s, (c i).gross
    let signed := 1000 * ∑ i ∈ s, (c i).net
    0.6065 < added ∧ added < 8.292 ∧
    116/10^37 < signed ∧ signed < 132/10^35 := by
  obtain ⟨a,b,d,e⟩ := history_mass s c
  have h₁ : 4539973257 < durationYears := by
    unfold durationYears
    linarith only [flight_years.2]
  have h₂ : durationYears < 4539973258 := by
    unfold durationYears
    linarith only [flight_years.1]
  have L := mul_le_mul hq.1 h₁.le (by norm_num) (by linarith only [hq.1])
  have U := mul_le_mul hq.2 h₂.le (by linarith only [h₁]) (by norm_num)
  rw [h,solarKg] at a b d e
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [a,L]
  · linarith only [b,U]
  · linarith only [d,L]
  · linarith only [e,U]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
