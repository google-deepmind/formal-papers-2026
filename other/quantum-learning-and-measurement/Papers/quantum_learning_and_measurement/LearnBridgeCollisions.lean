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

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Counting order-n windows with a repeated cell
-/

open Finset
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ}

/-- Assignments of n positions to m cells. -/
abbrev Cells (n m : ℕ) := Fin n → Fin m

/-- Increasing pairs of distinct positions. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  {p ∈ univ ×ˢ univ | p.1 < p.2}

/-- Assignments placing the specified pair in one cell. -/
def coincide (m : ℕ) (ij : Fin n × Fin n) : Finset (Cells n m) :=
  {r | r ij.1 = r ij.2}

/-- Assignments with at least one collision. -/
def repeated (n m : ℕ) := (pairs n).biUnion (coincide m)

theorem mem_repeated {r : Cells n m} : r ∈ repeated n m ↔ ¬ Function.Injective r := by
  constructor
  · intro hr hin
    obtain ⟨⟨i,j⟩, hij, he⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp hij).2.ne (hin (mem_filter.mp he).2)
  · intro hr
    unfold Function.Injective at hr
    push Not at hr
    obtain ⟨i,j,hij,hne⟩ := hr
    apply mem_biUnion.mpr
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(i,j), mem_filter.mpr ⟨by simp, h⟩, mem_filter.mpr ⟨mem_univ _,hij⟩⟩
    · exact ⟨(j,i), mem_filter.mpr ⟨by simp, h⟩, mem_filter.mpr ⟨mem_univ _,hij.symm⟩⟩

theorem coincide_count (m : ℕ) {ij : Fin (n + 1) × Fin (n + 1)} (hij : ij ∈ pairs (n + 1)) :
    #(coincide m ij) ≤ m^n := by
  have he : ij.2 ≠ ij.1 := (mem_filter.mp hij).2.ne'
  have hc : #(univ : Finset (Cells n m)) = m^n := by
    simp [Cells]
  rw [← hc]
  apply card_le_card_of_injOn (fun r => fun i => r (ij.1.succAbove i))
    (fun _ _ => mem_univ _)
  intro r hr s hs h
  have heq (l : Fin (n+1)) (hl : l ≠ ij.1) : r l = s l := by
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hl
    exact congrFun h i
  funext l
  by_cases hl : l = ij.1
  · rw [hl, (mem_filter.mp hr).2, (mem_filter.mp hs).2, heq ij.2 he]
  exact heq _ hl

theorem repeated_count (n m : ℕ) :
    #(repeated n m) ≤ n.choose 2 * m^(n-1) := by
  cases n with
  | zero => simp [repeated, pairs]
  | succ n =>
    unfold repeated
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun p hp => coincide_count m hp)).trans_eq
    rw [sum_const, pairs, Finset.card_product_filter_lt,
      card_univ, Fintype.card_fin, Nat.succ_sub_one]
    rfl


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
