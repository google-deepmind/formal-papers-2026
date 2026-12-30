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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFisher

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An orbital bit revealed on a fraction of encounters
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- The record only distinguishes the two exclusive regions. Any other outcome is blank. -/
def symbol (w : ℝ) (i : Bool) : Option Bool → ℝ
  | none => 1-w
  | some j => if i = j then w else 0

/-- `erased` is given by `t * symbol w true j + (1-t) * symbol w false j`. -/
def erased (w t : ℝ) (j : Option Bool) :=
  t * symbol w true j + (1-t) * symbol w false j

lemma erased_atoms (w t : ℝ) :
    erased w t none = 1-w ∧ erased w t (some true) = t*w ∧
      erased w t (some false) = (1-t)*w := by
  norm_num [erased,symbol]
  ring

lemma valid_symbol {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (i : Bool) : Law (symbol w i) := by
  constructor
  · rintro (_|j)
    · exact sub_nonneg.mpr hu
    exact ite_nonneg hw le_rfl
  cases i <;> norm_num [Fintype.sum_option,Fintype.sum_bool,symbol]

lemma erased_law {w t : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Law (erased w t) := by
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ht ((valid_symbol hw hu true).1 j))
      (mul_nonneg (sub_nonneg.mpr ht') ((valid_symbol hw hu false).1 j))
  simp only [erased,Finset.sum_add_distrib,← Finset.mul_sum,(valid_symbol hw hu _).2]
  ring

/-- `bitInfo` is given by `(∑ j, (p j * (Real.log (2*p j/(p j+q j))/Real.log 2) + q j * (Real.log
(2*q j/(p j+q j))/Real.log 2))) / 2`. -/
def bitInfo {A : Type*} [Fintype A] (p q : A → ℝ) :=
  (∑ j, (p j * (Real.log (2*p j/(p j+q j))/Real.log 2) +
      q j * (Real.log (2*q j/(p j+q j))/Real.log 2))) / 2

lemma blank (x : ℝ) : x * (Real.log (2*x/(x+x))/Real.log 2) = 0 := by
  by_cases hx : x = 0
  · rw [hx,zero_mul]
  rw [← two_mul,div_self (by positivity : 2*x ≠ 0),Real.log_one,zero_div,mul_zero]

lemma unique_bit {w : ℝ} (hw : 0 < w) :
    bitInfo (symbol w true) (symbol w false) = w := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [bitInfo,Fintype.sum_option,Fintype.sum_bool]
  simp only [symbol,blank,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
    zero_mul,zero_add,add_zero,mul_div_cancel_right₀ _ hw.ne',div_self hl,mul_one]
  ring
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
