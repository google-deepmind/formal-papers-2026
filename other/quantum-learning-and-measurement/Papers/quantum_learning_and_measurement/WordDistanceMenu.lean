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

public import Papers.quantum_learning_and_measurement.WordDistanceBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The competing measurement records and a fixed word
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision WordFamily
open scoped Matrix.Norms.L2Operator
variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
    {t r : ℝ}

variable [DecidableEq ι] {slots : Ω → Finset ι} {A : Ω → Type}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    [Fintype Ω] [∀ w, Fintype (A w)]

/-- `Wide` in the competing measurement records and a fixed word. -/
def Wide (slots : Ω → Finset ι) (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i))
    (d : Record) : Prop :=
  ∃ (A : Ω → Type) (a : ∀ w, Fintype (A w)),
    letI := a
    ∃ H : ∀ w, A w → Mat (Row n (slots w)), Test slots V H ∧ d = both slots H X Y

theorem wide (h : Test slots V H) (X Y : ∀ i, Mat (n i)) :
    Wide slots V X Y (both slots H X Y) := ⟨A,inferInstance,H,h,rfl⟩

theorem Wide.valid {d : Record} (h : Wide slots V X Y d) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) : d.valid := by
  obtain ⟨A,a,H,ht,rfl⟩ := h
  exact ⟨normalized ht hx,normalized ht hy⟩

omit [Fintype Ω]

theorem Available.valid {d : Record} (h : Available slots V X Y d)
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) : d.valid := by
  obtain ⟨w,hw⟩ := h
  exact hw.valid (fun i => hx i) (fun i => hy i)

theorem Available.exists_record [Nonempty Ω] [∀ i, Nonempty (n i)]
    (slots : Ω → Finset ι) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    ∃ d, Available slots V X Y d := by
  obtain ⟨w⟩ := ‹Nonempty Ω›
  obtain ⟨Z,u,H,K,h⟩ := WordBinary.list_sixth
    (V := onWord (slots w) V) (X := onWord (slots w) X) (Y := onWord (slots w) Y)
    (fun i => hv i) (fun i => hx i) (fun i => hy i)
  exact ⟨_,w,Or.inr ⟨_,Z,u,H,K,h,rfl⟩⟩

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
