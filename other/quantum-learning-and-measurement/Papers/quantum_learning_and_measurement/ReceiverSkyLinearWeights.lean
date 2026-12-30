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

public import Papers.quantum_learning_and_measurement.ReceiverSkyStellarTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Norm of the finite difference measurement on the pulse tape
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `coefficient` is given by `![-back g,3*back g+front g,-3*back g-3*front g,back g+3*front
g,-front g]`. -/
def coefficient (g : ClockTrace) : ClockTrace :=
  ![-back g,3*back g+front g,-3*back g-3*front g,back g+3*front g,-front g]

theorem expanded_det (f g : ClockTrace) :
    detPair f g = ∑ i, coefficient g i * f i := by
  simp [Fin.sum_univ_succ,coefficient,detPair,front,back]
  ring

theorem slots_injective : Function.Injective slots := by
  intro i j h
  have hi := (equal_samples i).2
  have hj := (equal_samples j).2
  rw [h,hj] at hi
  have hv : (j.val:ℝ) = (i.val:ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hv.symm)

/-- `responseFive` is given by `detPair (fiveRead e) g`. -/
def responseFive (g : ClockTrace) (e : Tape Times) := detPair (fiveRead e) g

theorem restrict_five (e : Tape Times) :
    ∑ i, ‖e (slots i)‖ ≤ ‖e‖ := by
  rw [PiLp.norm_eq_of_L1]
  have he : ∑ i ∈ Finset.univ.image slots, ‖e i‖ = ∑ i, ‖e (slots i)‖ :=
    Finset.sum_image slots_injective.injOn
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)

theorem response_sub (g : ClockTrace) (e v : Tape Times) :
    responseFive g (e - v) = responseFive g e - responseFive g v := by
  simp only [responseFive,expanded_det,fiveRead,PiLp.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem response_single (g : ClockTrace) (i : Fin 5) (b : ℂ) :
    responseFive g (slot (slots i) b) = coefficient g i * b := by
  simp only [responseFive,expanded_det,fiveRead]
  change ∑ j, coefficient g j * (PiLp.single 1 (slots i) b : Tape Times) (slots j) = _
  simp [PiLp.single_apply,slots_injective.eq_iff]

theorem response_norm (g : ClockTrace) (i : Fin 5)
    (hh : ∀ j, ‖coefficient g j‖ ≤ ‖coefficient g i‖) (e : Tape Times) :
    ‖responseFive g e‖ ≤ ‖coefficient g i‖ * ‖e‖ := by
  rw [responseFive,expanded_det]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (restrict_five e) (norm_nonneg (coefficient g i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hh j) (norm_nonneg _)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
