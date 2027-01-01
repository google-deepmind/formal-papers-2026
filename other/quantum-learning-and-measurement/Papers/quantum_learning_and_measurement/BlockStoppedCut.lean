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

public import Papers.quantum_learning_and_measurement.BlockStop

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Causal cancellation with a recorded stopping decision

The event includes the decision that i was charged. When i is delivered,
that decision is fixed on the whole subtree, as is its order relative to
every remaining label. If the program instead ends with i unused, then the
event is empty. No future charge status is conditioned on.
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

namespace Stopped

variable [Nonempty B] [Nonempty P]
  {order : Ω → OrderOf I} {readout : Readout Ω I B P} {s : Finset I} {E : Finset Ω}
  {ρ : Input I B P → Mat M} {live : Ω → Finset I}

theorem charged_cut (h : Stopped order readout live s E ρ)
    {x : Input I B P} {i j l : I} (hij : i ≠ j) (hil : i ≠ l)
    (hx : ∀ k, k ≠ i → Device (x k) ∨ traceOut (x k) = 0)
    (hxj : traceOut (x j) = 0)
    (hi : i ∈ s) (hj : j ∈ s) (hl : l ∈ s) :
    ∑ y ∈ E.filter (fun y => ((order y).time i < (order y).time j ∧
        (order y).time i < (order y).time l) ∧ i ∈ live y), readout y x = 0 := by
  induction h with
  | finish F pos complete charge born =>
    refine sum_eq_zero fun y hy => ?_
    rw [born y (mem_filter.mp hy).1, ignored_zero hj hxj, zero_mul]
  | branch label K complete next ih =>
    rw [← sum_fiberwise _ label]
    refine sum_eq_zero fun b _ => ?_
    simpa only [filter_filter, and_comm] using ih b hi hj hl
  | @use R _ _ s E ρ k hk before next ih =>
    by_cases hki : k = i
    · subst k
      rw [filter_true_of_mem]
      · exact next.tail_zero (fun a ha => hx a (mem_erase.mp ha).1)
          ⟨j, mem_erase.mpr ⟨hij.symm, hj⟩, hxj⟩
      · intro y hy
        exact ⟨⟨mem_later.mp (before y hy j hj hij), mem_later.mp (before y hy l hl hil)⟩,
          next.charged hy (notMem_erase i s)⟩
    by_cases hkl : k = j ∨ k = l
    · refine sum_eq_zero fun y hy => ?_
      obtain ⟨hy₁, ⟨hj', hl'⟩, _⟩ := mem_filter.mp hy
      have h₁ := mem_later.mp (before y hy₁ i hi hki)
      exfalso
      rcases hkl with rfl | rfl
      · exact (not_lt_of_ge h₁.le) hj'
      · exact (not_lt_of_ge h₁.le) hl'
    obtain ⟨hkj, hkl'⟩ := not_or.mp hkl
    exact ih (mem_erase.mpr ⟨Ne.symm hki, hi⟩) (mem_erase.mpr ⟨Ne.symm hkj, hj⟩)
      (mem_erase.mpr ⟨Ne.symm hkl', hl⟩)

variable [Fintype Ω] {σ : Mat M} {d : Type*} [Fintype d] [DecidableEq d]
  {m : Model (B × P) d}
  {t : Tester Ω I (Mat (Joint I B P))}

theorem marked_zeros (h : Stopped order readout live univ univ (fun _ => σ))
    (ht : ∀ y x, t.effect y (tensor univ x) = readout y x) (ho : t.order = order)
    (hs : ∀ G, traceOut (m.signed G) = 0) (hx : Device m.X) :
    Active.CutZero t m (wires I (B × P)) live := by
  intro i j l hij hil hjl T U V
  let x := Wires.replace m.X i j l T (m.signed U) (m.signed V)
  have hrest (k : I) (hk : k ≠ i) : Device (x k) ∨ traceOut (x k) = 0 := by
    simp only [x, Wires.replace, hk, ↓reduceIte]
    split_ifs
    · exact .inr (hs _)
    · exact .inr (hs _)
    · exact .inl hx
  have hj : traceOut (x j) = 0 := by simp [x, Wires.replace, hij.symm, hs]
  rw [← Wires.pack_replace _ _ hij hil hjl, Tester.event_apply, packed]
  simp only [ht, Tester.first, filter_filter, ho]
  simpa only [filter_filter] using
    h.charged_cut hij hil hrest hj (mem_univ _) (mem_univ _) (mem_univ _)

omit [Nonempty B] [Nonempty P] in
theorem ignore (h : Stopped order readout live univ univ (fun _ => σ))
    (ht : ∀ y x, t.effect y (tensor univ x) = readout y x)
    (hs : ∀ G, traceOut (m.signed G) = 0) :
    Active.Ignores t m (wires I (B × P)) live := by
  intro y j hj x G hg
  rw [packed, ht]
  exact h.unused (mem_univ _) hj (by rw [hg, hs])

theorem representation (h : Stopped order readout live univ univ (fun _ => σ))
    (hσ : 0 ≤ σ) :
    ∃ t : Tester Ω I (Mat (Joint I B P)),
      t.order = order ∧ (∀ y x, t.effect y (tensor univ x) = readout y x) := by
  have hex (y : Ω) := h.positive (initial hσ) (mem_univ y)
  choose f hf using hex
  exact ⟨⟨f, order⟩, rfl, hf⟩

end Stopped
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
