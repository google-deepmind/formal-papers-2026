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

public import Papers.quantum_learning_and_measurement.ReceiverSkyBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering both crossing laws forces exact recovery of each of their three messages
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `replay` is given by `∀ i j, ∑ t, p i t * k t j = p i j`. -/
def replay (p : Bool → Pointer → ℝ) (k : Pointer → Pointer → ℝ) :=
  ∀ i j, ∑ t, p i t * k t j = p i j

variable {k : Pointer → Pointer → ℝ} {w : ℝ}

lemma reduced_replay (h : replay (symbol w) k) (i : Bool) (j : Pointer) :
    (1-w)*k none j + w*k (some i) j = symbol w i j := by
  have a := h i j
  rw [Fintype.sum_option,Fintype.sum_bool] at a
  cases i <;> simpa [symbol] using a

lemma blank_excludes (hk : ∀ i, Law (k i)) (h : replay (symbol w) k)
    (hw : 0 < w) (hu : w < 1) (i : Bool) : k none (some i) = 0 := by
  have a := reduced_replay h (!i) (some i)
  have b : symbol w (!i) (some i) = 0 := by cases i <;> simp [symbol]
  rw [b] at a
  apply le_antisymm _ ((hk none).1 _)
  exact le_of_mul_le_mul_left (by
    rw [mul_zero]
    linarith only [a,mul_nonneg hw.le ((hk (some (!i))).1 (some i))]) (sub_pos.mpr hu)

theorem replay_identity (hk : ∀ i, Law (k i)) (h : replay (symbol w) k)
    (hw : 0 < w) (hu : w < 1) : k = pointe := by
  have h0 : k none none = 1 := by
    have e := (hk none).2
    rw [Fintype.sum_option,Fintype.sum_bool,blank_excludes hk h hw hu,
      blank_excludes hk h hw hu] at e
    simpa only [add_zero] using e
  funext i j
  cases i with
  | none =>
    cases j with
    | none => exact h0
    | some j => exact blank_excludes hk h hw hu j
  | some i =>
    have a := reduced_replay h i j
    cases j with
    | none =>
      rw [h0,symbol] at a
      change k (some i) none = 0
      exact (mul_eq_zero.mp (show w*k (some i) none = 0 by linarith only [a])).resolve_left hw.ne'
    | some j =>
      rw [blank_excludes hk h hw hu,mul_zero,zero_add,symbol] at a
      apply mul_left_cancel₀ hw.ne'
      simpa only [pointe,Option.some.injEq,mul_ite,mul_one,mul_zero] using a

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
