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

public import Papers.quantum_learning_and_measurement.StopHullStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The hull of a sorted input prefix

Positive endpoints enter a last-in-first-out stack. Zero-width alternatives
will be handled separately. Keeping the original indices preserves the
continuation chosen in each tie.
-/

namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] [LinearOrder K]
  {A B : ℕ → K} {i j n : ℕ} {xs : List ℕ}

/-- `hull` is given by `hull A B n if 0 < A (n + 1) then push A B (n + 1) prev else prev`. -/
def hull (A B : ℕ → K) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := hull A B n
    if 0 < A (n + 1) then push A B (n + 1) prev else prev

/-- `tipWidth` in the hull of a sorted input prefix. -/
def tipWidth (A : ℕ → K) : List ℕ → K
  | [] => 0
  | j :: _ => A j

/-- Fields of `Hull` for the hull of a sorted input prefix: `proper`, `indices`, `covers`, `last`.
-/
structure Hull (A B : ℕ → K) (n : ℕ) (xs : List ℕ) : Prop where
  /-- `Hull.proper` has type `Proper A B xs`. -/
  proper : Proper A B xs
  /-- `Hull.indices` has type `∀ i ∈ xs, 0 < i ∧ i ≤ n`. -/
  indices : ∀ i ∈ xs, 0 < i ∧ i ≤ n
  /-- `Hull.covers` has type `∀ i, 0 < i → i ≤ n → 0 < A i → Supports A B xs i`. -/
  covers : ∀ i, 0 < i → i ≤ n → 0 < A i → Supports A B xs i
  /-- `Hull.last` has type `tipWidth A xs = A n`. -/
  last : tipWidth A xs = A n

variable [IsStrictOrderedRing K]

theorem hull_spec (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → K) (n : ℕ) :
    Hull A B n (hull A B n) := by
  induction n with
  | zero =>
    exact ⟨trivial, by simp [hull], fun i hi hn => False.elim ((not_lt.mpr hn) hi), h₀.symm⟩
  | succ n ih =>
    rw [hull]
    dsimp only
    split
    next h =>
      have hp := push_spec ih.proper (Nat.succ_pos n) h
        (fun i hi => ⟨Nat.lt_succ_of_le (ih.indices i hi).2,
          ha ((ih.indices i hi).2.trans (Nat.le_succ n))⟩)
      refine ⟨hp.proper, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp (hp.subset i hi) with rfl | he
        · exact ⟨Nat.succ_pos n, le_rfl⟩
        exact ⟨(ih.indices _ he).1, Nat.le_succ_of_le (ih.indices _ he).2⟩
      · intro i hi hn hv
        rcases hn.eq_or_lt with he | he
        · subst i
          exact hp.covers _ List.mem_cons_self
        exact (ih.covers i hi (Nat.le_of_lt_succ he) hv).trans
          (fun j hj => hp.covers j (List.mem_cons_of_mem _ hj))
      · obtain ⟨j, rest, he, hw⟩ := hp.tip
        rw [he,tipWidth,hw]
    next h =>
      refine ⟨ih.proper, fun i hi => ⟨(ih.indices i hi).1, Nat.le_succ_of_le (ih.indices i hi).2⟩,
        ?_, ?_⟩
      · intro i hi hn hv
        exact False.elim (h (hv.trans_le (ha hn)))
      · rw [ih.last]
        exact le_antisymm (ha (Nat.le_succ _))
          ((not_lt.mp h).trans (h₀.symm.trans_le (ha (Nat.zero_le n))))

/-- Number of push invocations, including recursive calls after a pop. -/
def visits (A B : ℕ → K) (k : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: rest =>
    if A j = A k then
      if B k ≤ B j then 1 else visits A B k rest + 1
    else if Rises A B j (edge A B j k) rest then 1
    else visits A B k rest + 1

/-- `buildVisits` in the hull of a sorted input prefix. -/
def buildVisits (A B : ℕ → K) : ℕ → ℕ
  | 0 => 0
  | n + 1 => buildVisits A B n +
      if 0 < A (n + 1) then visits A B (n + 1) (hull A B n) else 0

omit [IsStrictOrderedRing K] in
theorem push_cost (A B : ℕ → K) (k : ℕ) (xs : List ℕ) :
    visits A B k xs + (push A B k xs).length ≤ xs.length + 2 := by
  induction xs with
  | nil => simp [visits,push]
  | cons j xs ih =>
    rw [visits, push]
    split_ifs <;> simp only [List.length_cons] <;> omega

omit [IsStrictOrderedRing K] in
theorem build_cost (A B : ℕ → K) (n : ℕ) :
    buildVisits A B n + (hull A B n).length ≤ 2 * n := by
  induction n with
  | zero => simp [buildVisits,hull]
  | succ n ih =>
    have hh := push_cost A B (n + 1) (hull A B n)
    rw [buildVisits,hull]
    dsimp only
    split_ifs <;> omega


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
