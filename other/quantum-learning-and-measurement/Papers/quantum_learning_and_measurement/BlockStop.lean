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

public import Papers.quantum_learning_and_measurement.BlockUnused

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A block with a decision to stop inside the block

The finish constructor permits any set of outstanding labels. Only deliveries
are charged. Recorded choices between deliveries are arbitrary Kraus
instruments. The recorded order extends the order of actual deliveries to the
whole cap. The extension amongst unused sites is immaterial.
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

/-- Stopped in A block with a decision to stop inside the block. -/
inductive Stopped (order : Ω → OrderOf I) (readout : Readout Ω I B P)
    (live : Ω → Finset I) :
    {M : Type u} → [Fintype M] → [DecidableEq M] →
    Finset I → Finset Ω → (Input I B P → Mat M) → Prop
  | finish {M : Type u} [Fintype M] [DecidableEq M] {s : Finset I} {E : Finset Ω}
      {ρ : Input I B P → Mat M} (F : Ω → Mat M)
      (pos : ∀ y ∈ E, 0 ≤ F y)
      (complete : ∑ y ∈ E, F y = 1)
      (charge : ∀ y ∈ E, live y = univ \ s)
      (born : ∀ y ∈ E, ∀ x, readout y x = ignored s x * Matrix.trace (F y * ρ x)) :
      Stopped order readout live s E ρ
  | branch {M N G : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] [Fintype G]
      {s : Finset I} {E : Finset Ω} {ρ : Input I B P → Mat M} {n : ℕ}
      (label : Ω → Fin n) (K : Fin n → G → Matrix N M ℂ)
      (complete : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1)
      (next : ∀ b, Stopped order readout live s (E.filter fun y => label y = b)
        (fun x => instrument (K b) (ρ x))) :
      Stopped order readout live s E ρ
  | use {R : Type u} [Fintype R] [DecidableEq R] {s : Finset I} {E : Finset Ω}
      {ρ : Input I B P → Mat (P × R)} (i : I) (hi : i ∈ s)
      (before : ∀ y ∈ E, ∀ j ∈ s, i ≠ j → j ∈ later (order y) i)
      (next : Stopped order readout live (s.erase i) E (fun x => channel (x i) (ρ x))) :
      Stopped order readout live s E ρ

variable {order : Ω → OrderOf I} {readout : Readout Ω I B P} {s : Finset I} {E : Finset Ω}
  {ρ : Input I B P → Mat M}


variable {live : Ω → Finset I}

theorem Circuit.stopped (h : Circuit order readout s E ρ) :
    Stopped order readout (fun _ => univ) s E ρ := by
  induction h with
  | finish F pos complete born =>
    exact .finish F pos complete (by simp) (by simpa [ignored] using born)
  | branch label K complete next ih => exact .branch label K complete ih
  | use i hi before next ih => exact .use i hi before ih

namespace Stopped

variable (h : Stopped order readout live s E ρ)

include h in
theorem charged {y : Ω} (hy : y ∈ E) {i : I} (hi : i ∉ s) : i ∈ live y := by
  induction h with
  | finish F pos complete charge born =>
    rw [charge y hy]
    exact mem_sdiff.mpr ⟨mem_univ _, hi⟩
  | branch label K complete next ih => exact ih (label y) (mem_filter.mpr ⟨hy, rfl⟩) hi
  | use k hk before next ih => exact ih hy (fun he => hi (mem_erase.mp he).2)

include h in
theorem unused {y : Ω} (hy : y ∈ E) {j : I} (hj : j ∉ live y)
    {x : Input I B P} (hx : traceOut (x j) = 0) : readout y x = 0 := by
  induction h with
  | @finish M _ _ s E ρ F pos complete charge born =>
    have hj' : j ∈ s := by
      by_contra hn
      apply hj
      rw [charge y hy]
      exact mem_sdiff.mpr ⟨mem_univ _, hn⟩
    rw [born y hy, ignored_zero hj' hx, zero_mul]
  | branch label K complete next ih => exact ih (label y) (mem_filter.mpr ⟨hy, rfl⟩)
  | use _ _ _ _ ih => exact ih hy

variable [Nonempty B] [Nonempty P]

include h in
theorem positive (hρ : Carries s ρ) {y : Ω} (hy : y ∈ E) :
    ∃ f : Mat (Joint I B P) →ₚ[ℂ] ℂ, ∀ x, f (tensor univ x) = readout y x := by
  induction h with
  | finish F pos complete charge born =>
    obtain ⟨f, hf⟩ := hρ.finishEarly (pos y hy)
    exact ⟨f, fun x => (hf x).trans (born y hy x).symm⟩
  | branch label K complete next ih =>
    exact ih (label y) (hρ.instrument (K _)) (mem_filter.mpr ⟨hy, rfl⟩)
  | use i hi before next ih => exact ih (hρ.deliver hi) hy

include h in
theorem tail {x : Input I B P} (hx : ∀ k ∈ s, Device (x k)) :
    ∑ y ∈ E, readout y x = Matrix.trace (ρ x) := by
  induction h with
  | @finish M _ _ s E ρ F pos complete charge born =>
    calc
      _ = ∑ y ∈ E, Matrix.trace (F y * ρ x) := by
        exact sum_congr rfl fun y hy => by rw [born y hy, ignored_one hx, one_mul]
      _ = _ := by rw [← trace_sum, ← Matrix.sum_mul, complete, Matrix.one_mul]
  | branch label K complete next ih =>
    rw [← sum_fiberwise _ label]
    exact (sum_congr rfl fun b _ => ih b hx).trans (instrument_tp K complete _)
  | use i hi before next ih =>
    exact (ih fun k hk => hx k (mem_erase.mp hk).2).trans (channel_tp _ (hx i hi) _)

include h in
/-- A remaining site with zero final trace kills the whole continuation.
Previously consumed inputs are arbitrary, including nonpositive insertions. -/
theorem tail_zero {x : Input I B P}
    (hx : ∀ k ∈ s, Device (x k) ∨ traceOut (x k) = 0)
    (hz : ∃ k ∈ s, traceOut (x k) = 0) :
    ∑ y ∈ E, readout y x = 0 := by
  induction h with
  | finish F pos complete charge born =>
    obtain ⟨k, hk, hzero⟩ := hz
    exact sum_eq_zero fun y hy => by rw [born y hy, ignored_zero hk hzero, zero_mul]
  | branch label K complete next ih =>
    rw [← sum_fiberwise _ label]
    exact sum_eq_zero fun b _ => ih b hx hz
  | @use R _ _ s E ρ i hi before next ih =>
    by_cases he : ∃ k ∈ s.erase i, traceOut (x k) = 0
    · exact ih (fun k hk => hx k (mem_erase.mp hk).2) he
    have hv : ∀ k ∈ s.erase i, Device (x k) := by
      intro k hk
      exact (hx k (mem_erase.mp hk).2).resolve_right (fun hzero => he ⟨k, hk, hzero⟩)
    obtain ⟨k, hk, hzero⟩ := hz
    have hki : k = i := by_contra fun hn => he ⟨k, mem_erase.mpr ⟨hn, hk⟩, hzero⟩
    subst k
    exact (next.tail hv).trans (zero_channel_trace hzero _)

end Stopped
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
