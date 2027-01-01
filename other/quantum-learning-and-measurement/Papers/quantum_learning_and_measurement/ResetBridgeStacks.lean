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

public import Papers.quantum_learning_and_measurement.ResetBridgeProfileLimit
public import Papers.quantum_learning_and_measurement.StopBridgeInventory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact trees for the full set of permutations of a multiset of lengths

A duration is available exactly when its count in the residual list
is positive. Every allowed edge removes a single occurrence.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open ResetInventory
namespace Tree
variable {m : Menu} {next : Fin m.L → Tree}
variable {γ : Angle} {t : Tree} {l : List ℕ} {N : ℕ}


/-- Stack in exact trees for the full set of permutations of a multiset of lengths. -/
inductive Stack (γ : Angle) : Tree → List ℕ → Prop where
  | done : Stack γ .done []
  | node {m : Menu} {next : Fin m.L → Tree} {l : List ℕ}
      (angle : ∀ i, m.γ i = γ)
      (allowed : ∀ i, m.allowed i ↔ i.val+1 ∈ l)
      (size : ∀ j ∈ l, 0 < j ∧ j ≤ m.L)
      (child : ∀ i, m.allowed i → Stack γ (next i) (l.erase (i.val+1)))
      (empty : ∀ i, ¬ m.allowed i → next i = .done) :
      Stack γ (.node m next) l

lemma stack_aux (γ : Angle) (N : ℕ) (l : List ℕ) (hp : ∀ j ∈ l, 0 < j) (hn : l.length ≤ N) :
    ∃ t, Stack γ t l := by
  classical
  induction N generalizing l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst l
    exact ⟨_,.done⟩
  | succ N ih =>
    by_cases h : l = []
    · subst l
      exact ⟨_,.done⟩
    have hex : ∃ i : Fin l.sum, i.val+1 ∈ l := by
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil l h
      have h' := hp j hj
      have h'' := List.le_sum_of_mem hj
      exact ⟨⟨j-1,by omega⟩,by simpa [Nat.sub_add_cancel h'] using hj⟩
    let m : Menu := ⟨l.sum,fun _ => γ,{i | i.val+1 ∈ l},hex⟩
    have he (i : Fin m.L) (hi : m.allowed i) : ∃ t, Stack γ t (l.erase (i.val+1)) :=
      ih _ (fun j hj => hp _ (List.erase_subset hj))
        (by rw [List.length_erase_of_mem (show i.val+1 ∈ l from hi)]; omega)
    let next := fun i => if hi : m.allowed i then (he i hi).choose else done
    refine ⟨_,Stack.node (m := m) (next := next) (fun _ => rfl) (fun _ => Iff.rfl)
      (fun j hj => ⟨hp j hj,List.le_sum_of_mem hj⟩) ?_ ?_⟩
    · intro i hi
      rw [show next i = _ from dite_eq_left hi]
      exact (he i hi).choose_spec
    · exact fun i hi => dite_eq_right hi

theorem stack_exists (γ : Angle) (l : List ℕ) (hp : ∀ j ∈ l, 0 < j) :
    ∃ t, Stack γ t l := stack_aux γ _ l hp le_rfl

/-- `durations` in exact trees for the full set of permutations of a multiset of lengths. -/
def durations : Tree → Set (List ℕ)
  | .done => {[]}
  | .node m next => {x | ∃ i, m.allowed i ∧ ∃ y ∈ (next i).durations, x = (i.val+1) :: y}

theorem Stack.durations (h : Stack γ t l) (x : List ℕ) :
    x ∈ t.durations ↔ x.Perm l := by
  induction h generalizing x with
  | done => simp [Tree.durations]
  | @node m next l _ ha hs _ _ ih =>
    rw [Tree.durations]
    constructor
    · rintro ⟨i,hi,y,hy,rfl⟩
      exact ((ih i hi y).mp hy |>.cons _).trans (List.perm_cons_erase ((ha i).mp hi)).symm
    · intro hx
      cases x with
      | nil =>
        have he := List.Perm.nil_eq hx
        obtain ⟨i,hi⟩ := m.available
        have hh := (ha i).mp hi
        simp [← he] at hh
      | cons j y =>
        have hj := hx.mem_iff.mp List.mem_cons_self
        obtain ⟨hp,hb⟩ := hs j hj
        let i : Fin m.L := ⟨j-1,by omega⟩
        have he : i.val+1 = j := Nat.sub_add_cancel hp
        have hi := (ha i).mpr (he.symm ▸ hj)
        refine ⟨i,hi,y,(ih i hi y).mpr ?_,by rw [he]⟩
        rw [he]
        exact (hx.trans (List.perm_cons_erase hj)).cons_inv

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
