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

public import Papers.quantum_learning_and_measurement.ResetBridgeRepeatedPhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact lists of possible durations in delayed and two-ending trees
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Tree

/-- `Orders` is given by `∀ l, l ∈ t.durations ↔ l ∈ xs`. -/
def Orders (t : Tree) (xs : List (List ℕ)) : Prop :=
  ∀ l, l ∈ t.durations ↔ l ∈ xs

namespace Orders
variable {A B t : Tree} {xs ys : List (List ℕ)}

theorem terminal : Orders .done [[]] := by
  intro l
  simp [durations]

theorem delay (h : Orders t xs) (γ : Angle) {n : ℕ} (hn : 0 < n) :
    Orders (delay γ n t) (xs.map (n :: ·)) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    intro l
    rw [Tree.delay,durations,Set.mem_ofPred_eq,List.mem_map]
    change (∃ i : Fin (n+1), i = Fin.last n ∧ ∃ y ∈ t.durations, l = (i.val+1)::y) ↔ _
    simp only [exists_eq_left,Fin.val_last]
    exact exists_congr fun y => and_congr (h y) eq_comm

theorem series (h : Orders t xs) (γ : Angle) {l : List ℕ} (hl : ∀ n ∈ l, 0 < n) :
    Orders (series γ l t) (xs.map (l ++ ·)) := by
  induction l with
  | nil => simpa [Tree.series] using h
  | cons n l ih =>
    have hh := (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))).delay γ
      (hl n List.mem_cons_self)
    simpa [Tree.series,List.map_map,Function.comp_def] using hh

theorem fixed (γ : Angle) {l : List ℕ} (hl : ∀ n ∈ l, 0 < n) :
    Orders (chain γ l) [l] := by
  simpa [chain] using terminal.series γ hl

theorem choice (w : Window) (hA : Orders A xs) (hB : Orders B ys) :
    Orders (w.tree A B) (xs.map (w.J :: ·) ++ ys.map (w.L :: ·)) := by
  intro l
  unfold Orders at hA hB
  rw [Window.tree,durations.eq_def,List.mem_append,List.mem_map,List.mem_map]
  change (∃ i : Fin w.L, (i = w.early ∨ i = w.late) ∧
    ∃ y ∈ (w.next A B i).durations, l = (i.val+1)::y) ↔ _
  have he : w.next A B w.early = A := by simp [Window.next]
  have hl : w.next A B w.late = B := by simp [Window.next,w.ordered.ne']
  constructor
  · rintro ⟨i,hi,y,hy,rfl⟩
    rcases hi with rfl|rfl
    · rw [he,hA] at hy
      exact Or.inl ⟨y,hy,by rw [w.early_succ]⟩
    · rw [hl,hB] at hy
      exact Or.inr ⟨y,hy,by rw [w.late_succ]⟩
  · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · exact ⟨w.early,Or.inl rfl,y,by rwa [he,hA],by rw [w.early_succ]⟩
    · exact ⟨w.late,Or.inr rfl,y,by rwa [hl,hB],by rw [w.late_succ]⟩

end Orders
end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
