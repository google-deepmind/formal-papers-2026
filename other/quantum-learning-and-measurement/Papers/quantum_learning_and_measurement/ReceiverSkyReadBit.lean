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

public import Papers.quantum_learning_and_measurement.ReceiverSkyIntensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Data processing for a recorded crossing label and an unknown source bias
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

variable {A : Type*}

/-- `processBit` is given by `∑ i, erased w t i * k i y`. -/
def processBit (k : Option Bool → A → ℝ) (w t : ℝ) (y : A) :=
  ∑ i, erased w t i * k i y

lemma measured_values (k : Option Bool → A → ℝ) (w t : ℝ) (y : A) :
    processBit k w t y = (1-w)*k none y +
      t*(w*k (some true) y) + (1-t)*(w*k (some false) y) := by
  rw [processBit,Fintype.sum_option,Fintype.sum_bool,(erased_atoms w t).1,
    (erased_atoms w t).2.1,(erased_atoms w t).2.2]
  ring

lemma measured_slope (k : Option Bool → A → ℝ) (w t : ℝ) (y : A) :
    deriv (fun u => processBit k w u y) t = w*k (some true) y - w*k (some false) y := by
  let a := w*k (some true) y
  let b := w*k (some false) y
  let c := (1-w)*k none y
  have h : HasDerivAt (fun u => c+u*a+(1-u)*b) (1*a+(-1)*b) t :=
    (((hasDerivAt_id' t).mul_const a).const_add c).add
      (((hasDerivAt_id' t).const_sub 1).mul_const b)
  simp only [measured_values]
  rw [h.deriv]
  unfold a b
  ring

theorem bit_data_processing [Fintype A] {k : Option Bool → A → ℝ} (hk : ∀ i, Law (k i))
    {w t : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    fisher (processBit k w) t ≤ w * priorF t := by
  have ht0 := sub_pos.mpr ht'
  unfold fisher
  calc
    _ ≤ ∑ y, (w*k (some true) y/t+w*k (some false) y/(1-t)) := by
      apply Finset.sum_le_sum
      intro y _
      rw [measured_slope,measured_values]
      exact mix_score (mul_nonneg hw ((hk _).1 _)) (mul_nonneg hw ((hk _).1 _))
        (mul_nonneg (sub_nonneg.mpr hu) ((hk _).1 _)) ht ht'
    _ = w * priorF t := by
      simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
        (hk _).2,mul_one,priorF]
      field_simp
      ring
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
