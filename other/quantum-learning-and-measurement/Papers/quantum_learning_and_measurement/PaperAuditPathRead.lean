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

public import Papers.quantum_learning_and_measurement.WordFamilyUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A choice between two uninformative devices can preserve the entire signal

The first slot emits a bit. Its value determines which of two further
slots is used. Each sequence has just one terminal answer.
-/

noncomputable section
namespace QuantumLearning.PathRead

open _root_.Papers.quantum_learning_and_measurement.Phase WordFamily Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder


/-- `space` in A choice between two uninformative devices can preserve the entire signal. -/
def space : Submodule ℝ (Mat Bool) where
  carrier := {T | T.trace = 0}
  zero_mem' := by simp
  add_mem' := by intro A B ha hb; simp only [Set.mem_ofPred_eq, trace_add] at *; rw [ha,hb,add_zero]
  smul_mem' := by intro a A ha; simp only [Set.mem_ofPred_eq, trace_smul] at *; rw [ha,smul_zero]

/-- Abbreviation for `Bool`. -/
abbrev ports (_ : Option Bool) := Bool
/-- `paths` is given by `{none, some b}`. -/
def paths (b : Bool) : Finset (Option Bool) := {none, some b}
/-- `family` is given by `fun _ => space`. -/
def family : Stream.Spaces ports := fun _ => space

/-- `effect` is given by `if i = none then diagonal fun a => if a = b then (1/2 : ℂ) else 0 else
(1/2 : ℝ) • 1`. -/
def effect (b : Bool) (i : Option Bool) : Mat Bool :=
  if i = none then diagonal fun a => if a = b then (1/2 : ℂ) else 0
  else (1/2 : ℝ) • 1

/-- `reader` in A choice between two uninformative devices can preserve the entire signal. -/
def reader (b : Bool) (_ : Unit) : Mat (Row ports (paths b)) :=
  Stream.tensor (n := fun _ : paths b => Bool) fun i => effect b i

lemma effect_pos (b : Bool) (i : Option Bool) : (effect b i).PosSemidef := by
  unfold effect
  split
  · apply PosSemidef.diagonal
    intro a
    simp only [Pi.zero_apply]
    split <;> norm_num [Complex.nonneg_iff]
  · exact PosSemidef.one.smul (by norm_num)

lemma full_trace {X : Mat Bool} (hp : proc space X) : X.trace = 2 := by
  have h : (X - 1).trace = 0 := hp.2
  rw [trace_sub] at h
  simpa using sub_eq_zero.mp h

lemma read_bit (X : Option Bool → Mat Bool) (b : Bool) (hp : proc space (X (some b))) :
    ((reader b ()) * Stream.tensor (onWord (paths b) X)).trace =
    X none b b / 2 := by
  unfold reader
  rw [Stream.tensor_pair]
  change (∏ i : paths b, (effect b i.val * X i.val).trace) = _
  rw [prod_coe_sort _ (fun i => (effect b i * X i).trace)]
  simp [paths, effect, trace_smul, full_trace hp, Complex.real_smul]
  simp [trace, Matrix.diag, Matrix.diagonal_mul]
  ring

theorem valid : Test paths family reader := by
  constructor
  · intro b _
    exact Stream.tensor_psd (fun i => effect_pos b i.val)
  · intro X hx
    have he (b : Bool) := read_bit X b (hx (some b))
    simp only [Fintype.sum_unique, he, Fintype.sum_bool]
    have h := full_trace (hx none)
    simp only [trace, diag_apply, Fintype.sum_bool] at h
    linear_combination h / 2

end QuantumLearning.PathRead
end

end Papers.quantum_learning_and_measurement
