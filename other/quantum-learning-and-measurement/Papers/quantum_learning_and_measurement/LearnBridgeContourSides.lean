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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickMetric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extracting the two ordered branches of an admissible word
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

/-- `Side` is given by `∀ u ∈ l, ∃ i t, t ∈ time ∧ u = atTime (b,i) t`. -/
def Side (b : Bool) (l : List (Stamp ι)) : Prop :=
  ∀ u ∈ l, ∃ i t, t ∈ time ∧ u = atTime (b,i) t

/-- `Valid` is given by `∃ u v, l.Perm (u ++ v) ∧ Side false u ∧ Side true v`. -/
def Valid (l : List (Stamp ι)) : Prop :=
  ∃ u v, l.Perm (u ++ v) ∧ Side false u ∧ Side true v

omit [Fintype ι] in
theorem valid_nil : Valid ([] : List (Stamp ι)) :=
  ⟨[],[],List.Perm.refl _,by simp [Side],by simp [Side]⟩

omit [Fintype ι] in
theorem Side.cons {b : Bool} (h : Side b l) (i : ι) (ht : t ∈ time) :
    Side b (atTime (b,i) t :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hm
  · exact ⟨i,t,ht,rfl⟩
  exact h u hm

omit [Fintype ι] in
theorem Valid.cons (h : Valid l) (a : Slot ι) (ht : t ∈ time) :
    Valid (atTime a t :: l) := by
  obtain ⟨u,v,he,hu,hv⟩ := h
  rcases a with ⟨_|_,i⟩
  · exact ⟨_::u,v,he.cons _,hu.cons i ht,hv⟩
  exact ⟨u,_::v,(he.cons _).trans List.perm_middle.symm,hu,hv.cons i ht⟩

omit [Fintype ι] in
theorem Valid.pair (h : Valid l) (a b : Slot ι) {z : Domain} (hz : z ∈ area) :
    Valid (addPair a b z l) := (h.cons b hz.1.2).cons a hz.1.1

theorem Side.sorted {b : Bool} (h : Side b l) : Side b (Wick.sorted l) :=
  fun u hu => h u ((List.mem_insertionSort _).mp hu)

theorem Side.before (h : Side false l) {u} (hu : u ∈ l) : u ≤ middle ι := by
  obtain ⟨i,t,ht,rfl⟩ := h u hu
  change (atTime (false,i) t).key ≤ (middle ι).key
  exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by
    change t-2 < 0
    linarith [show t < 1 from ht.2]))

theorem Side.after (h : Side true l) {u} (hu : u ∈ l) : middle ι ≤ u := by
  obtain ⟨i,t,ht,rfl⟩ := h u hu
  change (middle ι).key ≤ (atTime (true,i) t).key
  exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by
    change 0 < 2-t
    linarith [show t < 1 from ht.2]))

theorem Valid.split (h : Valid l) :
    ∃ u v, l.Perm (u ++ v) ∧ Side false u ∧ Side true v ∧
      Receiver.stock l = u ++ middle ι :: v := by
  obtain ⟨u,v,he,hu,hv⟩ := h
  have he' : l.Perm (sorted u ++ sorted v) :=
    he.trans ((List.perm_insertionSort _ _).append (List.perm_insertionSort _ _)).symm
  refine ⟨_,_,he',hu.sorted,hv.sorted,?_⟩
  have hm : (l ++ [middle ι]).Perm (sorted u ++ middle ι :: sorted v) :=
    List.perm_append_comm.trans ((he'.cons _).trans List.perm_middle.symm)
  rw [Receiver.stock,sorted_perm hm]
  apply List.Pairwise.insertionSort_eq
  refine List.pairwise_append.mpr ⟨List.pairwise_insertionSort _ _,
    List.pairwise_cons.mpr ⟨fun _ h => hv.sorted.after h,List.pairwise_insertionSort _ _⟩,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hu.sorted.before hx
  exact (hu.sorted.before hx).trans (hv.sorted.after hy)


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
