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

public import Papers.quantum_learning_and_measurement.BlockTester

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Causality from local trace preservation in a feedback tree

This is a last-output description. The initial state includes every register
retained from the common, fixed prefixes. Memory may change type at each step.
An instrument splits the observed histories. A delivery uses the assigned
process at one remaining label. Both operations preserve the sum of weights
on deterministic devices. No hypothesis about the weights of an order event
or the cancellation of a tangent occurs in this definition.

For the cut argument we only need agreement of terminal contractions on
assignments containing deterministic devices and at most one private flag.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

variable {D I A Ω : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace Tester

variable (t : Tester Ω I A) (w : Wires I D A) (valid : Mat D → Prop)

/-- A terminal tensor contraction will only be queried on this class of inputs. -/
def Probe (x : I → Mat D) : Prop :=
  (∀ i, valid (x i)) ∨
    ∃ i, 0 ≤ x i ∧ x i ≤ 1 ∧ ∀ j, j ≠ i → valid (x j)

/-- A realization by a finite feedback tree of instrument and delivery nodes.
The state function carries the unnormalized memory, including its dependence
on previously delivered labels. `s` lists outstanding labels and `E` the set
of all terminal outcomes descending from the current node. -/
inductive Flow : {Q : Type u} → (Q → ℂ) → Finset I → Finset Ω → ((I → Mat D) → Q) → Prop
  | stop {Q : Type u} {mass : Q → ℂ} {E : Finset Ω} {ρ : (I → Mat D) → Q}
      (agree : ∀ x, Probe valid x → t.event E (w.pack univ x) = mass (ρ x)) :
      Flow mass ∅ E ρ
  | instrument {Q : Type u} {mass : Q → ℂ} {s : Finset I} {E : Finset Ω}
      {ρ : (I → Mat D) → Q} {n : ℕ} (label : Ω → Fin n)
      {Q' : Fin n → Type u} (out : ∀ b, Q' b → ℂ) (op : ∀ b, Q → Q' b)
      (tp : ∀ z, ∑ b, out b (op b z) = mass z)
      (next : ∀ b, Flow (out b) s (E.filter fun y => label y = b) (fun x => op b (ρ x))) :
      Flow mass s E ρ
  | deliver {Q Q' : Type u} {mass : Q → ℂ} {s : Finset I} {E : Finset Ω}
      {ρ : (I → Mat D) → Q} (i : I) (hi : i ∈ s)
      (before : ∀ y ∈ E, ∀ j ∈ s, i ≠ j → j ∈ later (t.order y) i)
      (out : Q' → ℂ) (op : Mat D → Q → Q')
      (tp : ∀ M, valid M → ∀ z, out (op M z) = mass z)
      (next : Flow out (s.erase i) E (fun x => op (x i) (ρ x))) :
      Flow mass s E ρ

omit [Fintype I] [DecidableEq I] in
theorem split_event {n : ℕ} (E : Finset Ω) (label : Ω → Fin n) (z : A) :
    t.event E z = ∑ b, t.event (E.filter fun y => label y = b) z :=
  (sum_fiberwise E label (fun y => t.effect y z)).symm

namespace Flow

variable {t w valid} {Q : Type u} {mass : Q → ℂ} {ρ : (I → Mat D) → Q}
  {s : Finset I} {E : Finset Ω}

/-- Summing all later outcomes removes every remaining deterministic device. -/
theorem tail (h : t.Flow w valid mass s E ρ) {x : I → Mat D} (hp : Probe valid x)
    (hx : ∀ i ∈ s, valid (x i)) :
    t.event E (w.pack univ x) = mass (ρ x) := by
  induction h with
  | stop agree => exact agree x hp
  | instrument label out op tp _ ih =>
    rw [split_event t _ label, ← tp]
    exact sum_congr rfl fun b _ => ih b hx
  | deliver i hi _ _ _ tp _ ih =>
    rw [ih (fun j hj => hx j (mem_erase.mp hj).2), tp _ (hx i hi)]

variable [Fintype Ω] [DecidableEq Ω]

/-- Histories in which i finishes first among i,j,l can be cut as soon as i
finishes. Before then a delivery of j or l excludes the entire current branch.
The instrument case allows unrelated scheduling choices in different children. -/
theorem cut (h : t.Flow w valid mass s E ρ) {i j l : I} (hij : i ≠ j) (hil : i ≠ l)
    {x x' : I → Mat D} (hp : Probe valid x) (hp' : Probe valid x')
    (hx : ∀ k, k ≠ i → valid (x k)) (hx' : ∀ k, k ≠ i → valid (x' k))
    (same : ∀ k, k ≠ j → k ≠ l → x k = x' k)
    (hi : i ∈ s) (hj : j ∈ s) (hl : l ∈ s) (hρ : ρ x = ρ x') :
    t.event (E ∩ t.first i j l) (w.pack univ x) =
      t.event (E ∩ t.first i j l) (w.pack univ x') := by
  induction h with
  | stop => simp at hi
  | instrument label out op tp _ ih =>
    rw [split_event t _ label, split_event t (_ ∩ _) label]
    refine sum_congr rfl fun b _ => ?_
    rw [← filter_inter]
    exact ih b hi hj hl (congrArg (op b) hρ)
  | @deliver Q Q' mass s E ρ k hk before out op tp next ih =>
    by_cases hki : k = i
    · subst k
      have hsub : E ⊆ t.first i j l := fun y hy =>
        (t.mem_first).mpr ⟨before y hy j hj hij, before y hy l hl hil⟩
      rw [inter_eq_left.mpr hsub, next.tail hp (fun a ha => hx a (mem_erase.mp ha).1),
        next.tail hp' (fun a ha => hx' a (mem_erase.mp ha).1), same i hij hil, hρ]
    by_cases hkl : k = j ∨ k = l
    · have hemp : E ∩ t.first i j l = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
        have h₁ := mem_later.mp (before y hy₁ i hi hki)
        have h₂ : k ∈ later (t.order y) i := by
          rcases hkl with rfl | rfl
          · exact ((t.mem_first).mp hy₂).1
          · exact ((t.mem_first).mp hy₂).2
        exact (not_lt_of_ge h₁.le) (mem_later.mp h₂)
      rw [hemp, event_apply, event_apply, sum_empty, sum_empty]
    obtain ⟨hkj, hkl'⟩ := not_or.mp hkl
    exact ih (mem_erase.mpr ⟨Ne.symm hki, hi⟩) (mem_erase.mpr ⟨Ne.symm hkj, hj⟩)
      (mem_erase.mpr ⟨Ne.symm hkl', hl⟩) (by dsimp; rw [same k hkj hkl', hρ])

end Flow

end Tester


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
