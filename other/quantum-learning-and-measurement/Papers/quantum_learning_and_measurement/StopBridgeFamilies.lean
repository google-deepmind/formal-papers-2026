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

public import Papers.quantum_learning_and_measurement.StopBridgePriceTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}

/-- Fields of `Family` for the companion construction: `active`, `total`, `positive`. -/
structure Family (m : ℕ) (F : Set (List ℕ)) : Prop where
  /-- `Family.active` has type `F.Nonempty`. -/
  active : F.Nonempty
  /-- `Family.total` has type `∀ l ∈ F, l.sum = m`. -/
  total : ∀ l ∈ F, l.sum = m
  /-- `Family.positive` has type `∀ l ∈ F, ∀ i ∈ l, 0 < i`. -/
  positive : ∀ l ∈ F, ∀ i ∈ l, 0 < i

variable {F : Set (List ℕ)}

/-- `suffixes` is given by `{l | i :: l ∈ F}`. -/
def suffixes (F : Set (List ℕ)) (i : ℕ) : Set (List ℕ) := {l | i :: l ∈ F}

lemma Family.child (h : Family m F) (hi : (suffixes F i).Nonempty) :
    0 < i ∧ i ≤ m ∧ Family (m-i) (suffixes F i) := by
  obtain ⟨l,hl⟩ := hi
  have h0 := h.positive _ hl i List.mem_cons_self
  have ht := h.total _ hl
  rw [List.sum_cons] at ht
  refine ⟨h0,by omega,⟨⟨l,hl⟩,fun l hl => ?_,fun l hl i hi =>
    h.positive _ hl i (List.mem_cons_of_mem _ hi)⟩⟩
  have hh := h.total _ hl
  rw [List.sum_cons] at hh
  omega

lemma Family.empty (h : Family 0 F) : F = {[]} := by
  have he (l : List ℕ) (hl : l ∈ F) : l = [] := by
    cases l with
    | nil => rfl
    | cons i l =>
        obtain ⟨hp,h0,_⟩ := h.child (i:=i) ⟨l,hl⟩
        omega
  obtain ⟨l,hl⟩ := h.active
  rw [he l hl] at hl
  ext v
  exact ⟨he _,fun hv => (show v = [] from hv).symm ▸ hl⟩

lemma Family.no_nil (h : Family m F) (hm : 0 < m) : [] ∉ F := by
  intro he
  have ht := h.total [] he
  simp only [List.sum_nil] at ht
  omega

theorem Family.realized (h : Family m F) : ∃ t : Tree, t.allowed = F := by
  classical
  induction m using Nat.strong_induction_on generalizing F with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨.endRun,by rw [Tree.allowed,h.empty]⟩
    have hm' := Nat.pos_of_ne_zero hm
    let D := (range (m+1)).filter fun i => (suffixes F i).Nonempty
    have he (i : ℕ) : i ∈ D ↔ (suffixes F i).Nonempty := by
      refine ⟨fun hi => (mem_filter.mp hi).2,fun hi => ?_⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.child hi).2.1),hi⟩
    have hD : D.Nonempty := by
      obtain ⟨l,hl⟩ := h.active
      cases l with
      | nil => exact (h.no_nil hm' hl).elim
      | cons i l => exact ⟨i,(he i).mpr ⟨l,hl⟩⟩
    let d : Choices := ⟨D,hD,fun i hi => (h.child ((he i).mp hi)).1⟩
    have hex (i : ℕ) : ∃ t : Tree, i ∈ D → t.allowed = suffixes F i := by
      by_cases hi : i ∈ D
      · obtain ⟨hp,_,hh⟩ := h.child ((he i).mp hi)
        obtain ⟨t,ht⟩ := ih (m-i) (by omega) hh
        exact ⟨t,fun _ => ht⟩
      exact ⟨.endRun,fun hi' => (hi hi').elim⟩
    choose c hc using hex
    refine ⟨.node d c,?_⟩
    ext l
    cases l with
    | nil => exact iff_of_false Tree.nil_forbidden (h.no_nil hm')
    | cons i l =>
        rw [Tree.cons_allowed]
        constructor
        · rintro ⟨hi,hl⟩
          rwa [hc i hi] at hl
        · intro hl
          have hi := (he i).mpr ⟨l,hl⟩
          exact ⟨hi,by rw [hc i hi]; exact hl⟩

namespace Tree

/-- `Whole` is given by `∀ l ∈ t.allowed, l.sum = m`. -/
def Whole (m : ℕ) (t : Tree) : Prop := ∀ l ∈ t.allowed, l.sum = m

lemma family {t : Tree} (ht : Whole m t) : Family m t.allowed :=
  ⟨t.active,ht,fun _ h => positive h⟩

lemma Whole.child {d : Choices} {c : ℕ → Tree} (h : Whole m (.node d c)) (hi : i ∈ d.set) :
    i ≤ m ∧ Whole (m-i) (c i) := by
  have hh (l : List ℕ) (hl : l ∈ (c i).allowed) : i + l.sum = m :=
    (List.sum_cons).symm.trans (h _ ((cons_allowed _).mpr ⟨hi,hl⟩))
  obtain ⟨l,hl⟩ := (c i).active
  refine ⟨by have := hh l hl; omega,fun w hw => ?_⟩
  have := hh w hw
  omega

lemma Whole.limit {d : Choices} {c : ℕ → Tree} (h : Whole m (.node d c)) :
    d.last ≤ m := (h.child d.last_mem).1

end Tree

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
