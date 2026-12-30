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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionLabelTrain
public import Papers.quantum_learning_and_measurement.ReceiverDecisionPhysical
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The 600 scheduled pulses in seconds and physical field units
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- Abbreviation for `Slots template`. -/
abbrev Index := Slots template

/-- `seconds` is given by `500/6 * coeff i.2`. -/
def seconds (i : Index) := 500/6 * coeff i.2
/-- `sampled` is given by `(1/(10:ℝ)^70) • value (template.get i.1) i.2`. -/
def sampled (i : Index) := (1/(10:ℝ)^70) • value (template.get i.1) i.2

theorem pulse_count : Fintype.card Index = 600 := by
  simp [Index,Slots,template_size]

theorem seconds_pos (i : Index) : 0 < seconds i := by
  unfold seconds coeff
  generalize i.2 = j
  fin_cases j <;> norm_num

theorem duration : ∑ i : Index, seconds i = 100000 := by
  rw [Fintype.sum_prod_type]
  have h (j : Fin template.length) :
      ∑ i : Fin 3, seconds (j,i) = 500 := by
    norm_num [Fin.sum_univ_succ,seconds,coeff]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,template_size]
  norm_num

theorem physical_coefficient (i : Index) :
    actionScale (mass/2) diameter reduced (seconds i) * (1/10^70) =
      unitAction * coeff i.2 := by
  unfold actionScale seconds unitAction inertia
  ring

theorem scale_pos (i : Index) : 0 < actionScale (mass/2) diameter reduced (seconds i) := by
  have he := physical_coefficient i
  have h : 0 < coeff i.2 := by
    have h' (j : Fin 3) : 0 < coeff j := by fin_cases j <;> norm_num [coeff]
    exact h' i.2
  exact pos_of_mul_pos_left (he.trans_gt (mul_pos unit_pos h)) (by positivity)

theorem incident (i : Index) :
    fieldAt (mass/2) diameter reduced seconds i earth = sampled i := by
  change (actionScale (mass/2) diameter reduced (seconds i))⁻¹ •
    ((unitAction * coeff i.2) • value (template.get i.1) i.2) = _
  rw [← physical_coefficient i,smul_smul,inv_mul_cancel_left₀ (scale_pos i).ne']
  rfl

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
