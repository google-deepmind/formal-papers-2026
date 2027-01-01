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

public import Papers.quantum_learning_and_measurement.BlockDelivery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A concrete adaptive quantum experiment

A finite tree has Kraus instruments, deliveries of outstanding channels, and
final positive-operator-valued measurements. The laboratory memory type and
size may change. The terminal outcome assignment completely specifies a
function of the individual Choi inputs. Its positive tester representation
and the abstract local preservation laws are both proved from the primitives.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

namespace Last

open Registers

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
  {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]

/-- Abbreviation for `I → Mat (B × P)`. -/
abbrev Input (I B P : Type*) := I → Mat (B × P)
/-- Abbreviation for `Ω → Input I B P → ℂ`. -/
abbrev Readout (Ω I B P : Type*) := Ω → Input I B P → ℂ

/-- One description of the operational calculation for an arbitrary lab state.
At a delivery the input register P may be entangled with the whole remaining
memory R. Instruments can decide which specimen will deliver next. -/
inductive Circuit (order : Ω → OrderOf I) (readout : Readout Ω I B P) :
    {M : Type u} → [Fintype M] → [DecidableEq M] →
    Finset I → Finset Ω → (Input I B P → Mat M) → Prop
  | finish {M : Type u} [Fintype M] [DecidableEq M] {E : Finset Ω}
      {ρ : Input I B P → Mat M} (F : Ω → Mat M)
      (pos : ∀ y ∈ E, 0 ≤ F y)
      (complete : ∑ y ∈ E, F y = 1)
      (born : ∀ y ∈ E, ∀ x, readout y x = Matrix.trace (F y * ρ x)) :
      Circuit order readout ∅ E ρ
  | branch {M N G : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] [Fintype G]
      {s : Finset I} {E : Finset Ω} {ρ : Input I B P → Mat M} {n : ℕ}
      (label : Ω → Fin n) (K : Fin n → G → Matrix N M ℂ)
      (complete : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1)
      (next : ∀ b, Circuit order readout s (E.filter fun y => label y = b)
        (fun x => instrument (K b) (ρ x))) :
      Circuit order readout s E ρ
  | use {R : Type u} [Fintype R] [DecidableEq R] {s : Finset I} {E : Finset Ω}
      {ρ : Input I B P → Mat (P × R)} (i : I) (hi : i ∈ s)
      (before : ∀ y ∈ E, ∀ j ∈ s, i ≠ j → j ∈ later (order y) i)
      (next : Circuit order readout (s.erase i) E (fun x => channel (x i) (ρ x))) :
      Circuit order readout s E ρ

variable {order : Ω → OrderOf I} {readout : Readout Ω I B P} {s : Finset I} {E : Finset Ω}
  {ρ : Input I B P → Mat M}

namespace Circuit

variable [Nonempty B] [Nonempty P]

/-- Positivity of the full tester effects, including on entangled joint inputs.
The statement also holds on a subtree reached through an earlier instrument. -/
theorem positive (h : Circuit order readout s E ρ) (hρ : Carries s ρ)
    {y : Ω} (hy : y ∈ E) :
    ∃ f : Mat (Joint I B P) →ₚ[ℂ] ℂ, ∀ x, f (tensor univ x) = readout y x := by
  induction h with
  | finish F pos complete born =>
    obtain ⟨f, hf⟩ := hρ.finish (pos y hy)
    exact ⟨f, fun x => (hf x).trans (born y hy x).symm⟩
  | branch label K complete next ih =>
    exact ih (label y) (hρ.instrument (K _)) (mem_filter.mpr ⟨hy, rfl⟩)
  | use i hi before next ih => exact ih (hρ.deliver hi) hy

omit [Nonempty P] in
theorem flow (h : Circuit order readout s E ρ)
    {t : Tester Ω I (Mat (Joint I B P))}
    (ht : ∀ y x, t.effect y (tensor univ x) = readout y x) (ho : t.order = order) :
    t.Flow (wires I (B × P)) Device Matrix.trace s E ρ := by
  induction h with
  | @finish M _ _ E ρ F pos complete born =>
    apply Tester.Flow.stop
    intro x _
    rw [Tester.event_apply, packed]
    calc
      _ = ∑ y ∈ E, Matrix.trace (F y * ρ x) :=
        sum_congr rfl fun y hy => (ht y x).trans (born y hy x)
      _ = _ := by rw [← trace_sum, ← Matrix.sum_mul, complete, Matrix.one_mul]
  | @branch M N G _ _ _ _ _ s E ρ n label K complete next ih =>
    exact Tester.Flow.instrument (Q' := fun _ => Mat N) label (fun _ => Matrix.trace)
      (fun b => instrument (K b)) (instrument_tp K complete) ih
  | use i hi before next ih =>
    exact Tester.Flow.deliver i hi (by rw [ho]; exact before) Matrix.trace channel channel_tp ih

variable [Fintype Ω] {σ : Mat M}

theorem representation (h : Circuit order readout univ univ (fun _ => σ)) (hσ : 0 ≤ σ) :
    ∃ t : Tester Ω I (Mat (Joint I B P)),
      t.order = order ∧
      (∀ y x, t.effect y (tensor univ x) = readout y x) ∧
      t.Flow (wires I (B × P)) Device Matrix.trace univ univ (fun _ => σ) := by
  have hex (y : Ω) := h.positive (initial hσ) (mem_univ y)
  choose f hf using hex
  let t : Tester Ω I (Mat (Joint I B P)) := ⟨f, order⟩
  exact ⟨t, rfl, hf, h.flow (t := t) hf rfl⟩

end Circuit
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
