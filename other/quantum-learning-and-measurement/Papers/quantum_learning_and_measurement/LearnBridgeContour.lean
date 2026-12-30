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

public import Papers.quantum_learning_and_measurement.LearnBridgeEscapeModes
public import Mathlib.Data.List.Sort

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Time ordering on the two sides of a receiver observable
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

/-- Abbreviation for `Bool × ι`. -/
abbrev Slot (ι : Type) := Bool × ι
/-- Abbreviation for `Option (Slot ι)`. -/
abbrev Tag (ι : Type) := Option (Slot ι)

/-- Fields of `Stamp` for time ordering on the two sides of a receiver observable: `label`,
`date`. -/
structure Stamp (ι : Type) where
  /-- `Stamp.label` has type `Tag ι`. -/
  label : Tag ι
  /-- `Stamp.date` has type `ℝ`. -/
  date : ℝ

/-- `clock` is given by `match a with | none => t | some (false,_) => t - 2 | some (true,_) => 2 -
t`. -/
def clock (a : Tag ι) (t : ℝ) : ℝ :=
  match a with
  | none => t
  | some (false,_) => t - 2
  | some (true,_) => 2 - t

omit [Fintype ι] in
theorem clock_continuous (a : Tag ι) : Continuous (clock a) := by
  rcases a with _ | ⟨_|_,i⟩ <;> unfold clock <;> fun_prop

omit [Fintype ι] in
theorem clock_injective (a : Tag ι) : Function.Injective (clock a) := by
  rcases a with _ | ⟨_|_,i⟩ <;> intro x y h <;> simp only [clock] at h <;> linarith

/-- `number` is given by `(Fintype.equivFin (Tag ι) a).val`. -/
def number (a : Tag ι) := (Fintype.equivFin (Tag ι) a).val

/-- `Stamp.key` is given by `toLex (clock x.label x.date, number x.label)`. -/
def Stamp.key (x : Stamp ι) := toLex (clock x.label x.date, number x.label)

theorem key_injective : Function.Injective (Stamp.key (ι := ι)) := by
  rintro ⟨a,t⟩ ⟨b,s⟩ h
  change toLex (clock a t, number a) = toLex (clock b s, number b) at h
  have he := congrArg ofLex h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hab : a = b := (Fintype.equivFin _).injective (Fin.ext h₂)
  subst b
  rw [clock_injective _ h₁]

instance : LinearOrder (Stamp ι) := LinearOrder.lift' Stamp.key key_injective

/-- `atTime` is given by `⟨some a,t⟩`. -/
def atTime (a : Slot ι) (t : ℝ) : Stamp ι := ⟨some a,t⟩

/-- `middle` is given by `⟨none,0⟩`. -/
def middle (ι : Type) : Stamp ι := ⟨none,0⟩

/-- `sorted` is given by `l.insertionSort (· ≤ ·)`. -/
def sorted (l : List (Stamp ι)) := l.insertionSort (· ≤ ·)

theorem sorted_perm {l r : List (Stamp ι)} (h : l.Perm r) : sorted l = sorted r :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm))

theorem sorted_length (l : List (Stamp ι)) : (sorted l).length = l.length :=
  List.length_insertionSort _ _

theorem earlier_right {z : ℝ × ℝ} (hz : z ∈ Dual.triangle 0 1) (a : Slot ι) (i : ι) :
    atTime a z.1 ≤ atTime (true,i) z.2 := by
  change (atTime a z.1).key ≤ (atTime (true,i) z.2).key
  apply Prod.Lex.toLex_le_toLex.mpr
  left
  have ht : z.1 < 1 := hz.1.1.2
  have hs : z.2 < z.1 := hz.2
  rcases a with ⟨_|_,j⟩ <;> simp only [atTime,clock] <;> linarith

theorem earlier_left {z : ℝ × ℝ} (hz : z ∈ Dual.triangle 0 1) (a : Slot ι) (i : ι) :
    atTime (false,i) z.2 ≤ atTime a z.1 := by
  change (atTime (false,i) z.2).key ≤ (atTime a z.1).key
  apply Prod.Lex.toLex_le_toLex.mpr
  left
  have ht : z.1 < 1 := hz.1.1.2
  have hs : z.2 < z.1 := hz.2
  rcases a with ⟨_|_,j⟩ <;> simp only [atTime,clock] <;> linarith


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
