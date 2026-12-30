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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFiveDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The invisible signals are exactly a quadratic background and one rival
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

theorem two_differences_zero (f : ClockTrace) (hf : front f = 0) (hg : back f = 0) :
    ∃ a b c : ℂ, ∀ i : Fin 5, f i = a+b*i.val + c*(i.val:ℂ)^2 := by
  refine ⟨f 0,(4*f 1-3*f 0-f 2)/2,(f 2-2*f 1+f 0)/2,?_⟩
  unfold front at hf
  unfold back at hg
  intro i
  fin_cases i <;> norm_num
  all_goals first | ring1 | linear_combination hf | linear_combination 3*hf+hg

theorem nonflat_rival (j : Fin 12) : front (nominal j) ≠ 0 ∨ back (nominal j) ≠ 0 := by
  have h : ∃ i : Fin 12, i ≠ j := exists_ne j
  obtain ⟨i,hi⟩ := h
  by_contra! hn
  exact independent_pair i j hi (by rw [detPair,hn.1,hn.2];ring)

theorem fit_one_rival (f g : ClockTrace)
    (hg : front g ≠ 0 ∨ back g ≠ 0) (h : detPair f g = 0) :
    ∃ z : ℂ, front f = z*front g ∧ back f = z*back g := by
  unfold detPair at h
  rcases hg with hg|hg
  · refine ⟨front f / front g,(div_mul_cancel₀ _ hg).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hg]
    linear_combination -h
  · refine ⟨back f / back g,?_,(div_mul_cancel₀ _ hg).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff hg]
    linear_combination h

/-- Exactly the allowed backgrounds are invisible to the measurement. -/
theorem full_kernel (j : Fin 12) (v : Tape Times) :
    v ∈ rejectedBy (nominal j) ↔ interferes j v := by
  refine ⟨?_,fun h => rejected h⟩
  intro h
  obtain ⟨z,hf,hg⟩ := fit_one_rival (fiveRead v) _ (nonflat_rival j) h
  let r : ClockTrace := fun k => fiveRead v k - z*nominal j k
  have ha : front r = 0 := by
    unfold front at hf
    unfold front r
    linear_combination hf
  have hb : back r = 0 := by
    unfold back at hg
    unfold back r
    linear_combination hg
  obtain ⟨a,b,c,hq⟩ := two_differences_zero r ha hb
  refine ⟨a,b,c,z,fun i => ?_⟩
  exact sub_eq_iff_eq_add.mp (hq i)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
