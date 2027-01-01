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

public import Papers.quantum_learning_and_measurement.StopHullCore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational lower hull by deletion of middle vertices

The stack begins at the rightmost vertex. Inserting a point can pop
a previous vertex when the widths tie or the slope test fails. The
invariant retains the maximum of every linear functional B i + t * A i.
This also certifies the supporting inequalities at deleted endpoints.
-/

namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] [LinearOrder K]
  {A B : ℕ → K} {i j k : ℕ} {xs ys : List ℕ} {t : K}

/-- `edge` is given by `(B i - B j) / (A j - A i)`. -/
def edge (A B : ℕ → K) (i j : ℕ) := (B i - B j) / (A j - A i)

/-- `line` is given by `B i + t * A i`. -/
def line (A B : ℕ → K) (t : K) (i : ℕ) := B i + t * A i

/-- `Rises` in rational lower hull by deletion of middle vertices. -/
def Rises (A B : ℕ → K) (j : ℕ) (t : K) : List ℕ → Prop
  | [] => True
  | i :: _ => edge A B i j < t

instance (A B : ℕ → K) (j : ℕ) (t : K) (xs : List ℕ) : Decidable (Rises A B j t xs) := by
  cases xs <;> unfold Rises <;> infer_instance

/-- `Chain` in rational lower hull by deletion of middle vertices. -/
def Chain (A B : ℕ → K) (j : ℕ) : List ℕ → Prop
  | [] => 0 < j ∧ 0 < A j
  | i :: rest => 0 < j ∧ 0 < A j ∧ i < j ∧ A i < A j ∧
      Rises A B i (edge A B i j) rest ∧ Chain A B i rest

/-- `Proper` in rational lower hull by deletion of middle vertices. -/
def Proper (A B : ℕ → K) : List ℕ → Prop
  | [] => True
  | j :: rest => Chain A B j rest

/-- `Supports` is given by `∀ t, ∃ j ∈ xs, line A B t i ≤ line A B t j`. -/
def Supports (A B : ℕ → K) (xs : List ℕ) (i : ℕ) : Prop :=
  ∀ t, ∃ j ∈ xs, line A B t i ≤ line A B t j

/-- `push` in rational lower hull by deletion of middle vertices. -/
def push (A B : ℕ → K) (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | j :: rest =>
    if A j = A k then
      if B k ≤ B j then j :: rest else push A B k rest
    else if Rises A B j (edge A B j k) rest then k :: j :: rest
    else push A B k rest

theorem Chain.head (h : Chain A B j xs) : 0 < j ∧ 0 < A j := by
  cases xs with
  | nil => exact h
  | cons i rest => exact ⟨h.1,h.2.1⟩

theorem Chain.tail (h : Chain A B j xs) : Proper A B xs := by
  cases xs with
  | nil => trivial
  | cons i rest => exact h.2.2.2.2.2

theorem Chain.mem (h : Chain A B j xs) (hi : i ∈ xs) : i < j ∧ A i < A j := by
  induction xs generalizing j with
  | nil => simp at hi
  | cons u ys ih =>
    obtain ⟨_,_,huj,hA,_,ht⟩ := h
    rcases List.mem_cons.mp hi with rfl | he
    · exact ⟨huj,hA⟩
    obtain ⟨hp,hq⟩ := ih ht he
    exact ⟨hp.trans huj,hq.trans hA⟩

theorem supports_self (hi : i ∈ xs) : Supports A B xs i :=
  fun _ => ⟨i,hi,le_rfl⟩

theorem Supports.trans (h : Supports A B xs i) (hh : ∀ j ∈ xs, Supports A B ys j) :
    Supports A B ys i := by
  intro t
  obtain ⟨j,hj,he⟩ := h t
  obtain ⟨k,hk,hf⟩ := hh j hj t
  exact ⟨k,hk,he.trans hf⟩

/-- Fields of `Insertion` for rational lower hull by deletion of middle vertices: `proper`,
`subset`, `covers`, `tip`. -/
structure Insertion (A B : ℕ → K) (k : ℕ) (xs ys : List ℕ) : Prop where
  /-- `Insertion.proper` has type `Proper A B ys`. -/
  proper : Proper A B ys
  /-- `Insertion.subset` has type `∀ j ∈ ys, j ∈ k :: xs`. -/
  subset : ∀ j ∈ ys, j ∈ k :: xs
  /-- `Insertion.covers` has type `∀ j ∈ k :: xs, Supports A B ys j`. -/
  covers : ∀ j ∈ k :: xs, Supports A B ys j
  /-- `Insertion.tip` has type `∃ j rest, ys = j :: rest ∧ A j = A k`. -/
  tip : ∃ j rest, ys = j :: rest ∧ A j = A k

theorem Insertion.skip (h : Insertion A B k xs ys) (hs : Supports A B (k :: xs) j) :
    Insertion A B k (j :: xs) ys := by
  refine ⟨h.proper, ?_, ?_, h.tip⟩
  · intro i hi
    rcases List.mem_cons.mp (h.subset i hi) with rfl | hm <;> simp [*]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact h.covers _ List.mem_cons_self
    rcases List.mem_cons.mp hm with rfl | ht
    · exact hs.trans h.covers
    exact h.covers _ (List.mem_cons_of_mem _ ht)

variable [IsStrictOrderedRing K]

theorem edge_le (ha : A i < A j) :
    edge A B i j ≤ t ↔ line A B t i ≤ line A B t j := by
  rw [edge, div_le_iff₀ (sub_pos.mpr ha), line, line]
  constructor <;> intro h <;> linarith

theorem le_edge (ha : A i < A j) :
    t ≤ edge A B i j ↔ line A B t j ≤ line A B t i := by
  rw [edge, le_div_iff₀ (sub_pos.mpr ha), line, line]
  constructor <;> intro h <;> linarith

theorem skip_middle (h : Chain A B j xs) (hk : A j < A k)
    (hr : ¬ Rises A B j (edge A B j k) xs) : Supports A B (k :: xs) j := by
  cases xs with
  | nil => exact (hr trivial).elim
  | cons i rest =>
    have hh : edge A B j k ≤ edge A B i j := not_lt.mp hr
    intro t
    rcases le_total (edge A B j k) t with ht | ht
    · exact ⟨k, by simp, (edge_le hk).mp ht⟩
    · exact ⟨i, by simp, (le_edge h.2.2.2.1).mp (ht.trans hh)⟩

theorem push_spec (hp : Proper A B xs) (h₀ : 0 < k) (ha : 0 < A k)
    (hb : ∀ j ∈ xs, j < k ∧ A j ≤ A k) :
    Insertion A B k xs (push A B k xs) := by
  induction xs with
  | nil =>
    exact ⟨⟨h₀,ha⟩,fun _ h => h,fun _ h => supports_self h, k,[],rfl,rfl⟩
  | cons j xs ih =>
    change Chain A B j xs at hp
    have hj := hb j List.mem_cons_self
    have hi := ih hp.tail (fun i h => hb i (List.mem_cons_of_mem _ h))
    rw [push]
    split
    next he =>
      split
      next hv =>
        refine ⟨hp, fun _ h => List.mem_cons_of_mem _ h, ?_, j, xs, rfl, he⟩
        intro i hi'
        rcases List.mem_cons.mp hi' with rfl | hm
        · intro t
          refine ⟨j, List.mem_cons_self, ?_⟩
          rw [line, line, he]
          exact add_le_add_left hv _
        exact supports_self hm
      next hv =>
        refine hi.skip fun t => ⟨k, List.mem_cons_self, ?_⟩
        rw [line, line, he]
        exact add_le_add_left (not_le.mp hv).le _
    next he =>
      have hw := hj.2.lt_of_ne he
      split
      next hr =>
        exact ⟨⟨h₀,ha,hj.1,hw,hr,hp⟩,fun _ h => h,fun _ h => supports_self h,k,_,rfl,rfl⟩
      next hr => exact hi.skip (skip_middle hp hw hr)


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
