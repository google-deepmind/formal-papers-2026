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

public import Papers.quantum_learning_and_measurement.WordDistanceHundred

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Classically selected sequences of fresh experiments
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision

namespace Record

/-- `empty` is given by `⟨Unit,inferInstance,fun _ => 1,fun _ => 1⟩`. -/
def empty : Record := ⟨Unit,inferInstance,fun _ => 1,fun _ => 1⟩

/-- `follow` is given by `⟨Σ a, (g a).alphabet, inferInstance, fun y => d.p y.1 * (g y.1).p y.2,
fun y => d.q y.1 * (g y.1).q y.2⟩`. -/
def follow (d : Record) (g : d.alphabet → Record) : Record :=
  ⟨Σ a, (g a).alphabet, inferInstance, fun y => d.p y.1 * (g y.1).p y.2,
    fun y => d.q y.1 * (g y.1).q y.2⟩

/-- `copies` in classically selected sequences of fresh experiments. -/
def copies (d : Record) : ℕ → Record
  | 0 => empty
  | n+1 => d.follow (fun _ => d.copies n)

variable {d : Record} {g : d.alphabet → Record}

theorem valid_empty : empty.valid := by
  change Law (fun _ : Unit => (1:ℝ)) ∧ Law (fun _ : Unit => (1:ℝ))
  simp [Law]

theorem follow_valid (hd : d.valid) (hg : ∀ a, (g a).valid) :
    (d.follow g).valid := by
  refine ⟨⟨fun y => mul_nonneg (hd.1.1 _) ((hg _).1.1 _),?_⟩,
    ⟨fun y => mul_nonneg (hd.2.1 _) ((hg _).2.1 _),?_⟩⟩
  · change (∑ k : Σ a, (g a).alphabet, d.p k.1 * (g k.1).p k.2) = 1
    simp only [Fintype.sum_sigma,← Finset.mul_sum, (hg _).1.2,mul_one,hd.1.2]
  · change (∑ k : Σ a, (g a).alphabet, d.q k.1 * (g k.1).q k.2) = 1
    simp only [Fintype.sum_sigma,← Finset.mul_sum, (hg _).2.2,mul_one,hd.2.2]

theorem empty_h : empty.h = 0 := by
  change distSq (fun _ : Unit => 1) (fun _ : Unit => 1) = 0
  simp [distSq,affinity]

theorem follow_h (hd : d.valid) (g : d.alphabet → Record) :
    (d.follow g).h = d.h + ∑ a, (Real.sqrt (d.p a)*Real.sqrt (d.q a))*(g a).h := by
  change distSq (A := Σ a, (g a).alphabet) (fun y => d.p y.1 * (g y.1).p y.2)
    (fun y => d.q y.1 * (g y.1).q y.2) = _
  simp only [h,distSq,affinity,Fintype.sum_sigma,Real.sqrt_mul (hd.1.1 _),
    Real.sqrt_mul (hd.2.1 _)]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [sub_add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

end Record

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
