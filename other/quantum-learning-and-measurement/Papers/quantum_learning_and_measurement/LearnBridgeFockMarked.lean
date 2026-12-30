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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockRescale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Removing the control observable from the ordered list of bath fields
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)
open Wick.Receiver (stock)

/-- `marked` is given by `l.filter (fun z => z.label.isSome)`. -/
def marked (l : List (Stamp ι)) := l.filter (fun z => z.label.isSome)

omit [Fintype ι] in
theorem marked_stamps (u : Row (Slot ι) n) (t : Row ℝ n) :
    marked (stamps u t) = stamps u t := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem marked_sorted (u : Row (Slot ι) n) (t : Row ℝ n) :
    marked (stock (stamps u t)) = sorted (stamps u t) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    ((List.pairwise_insertionSort (· ≤ ·) (stamps u t ++ [middle ι])).sublist
      (List.filter_sublist)) (List.pairwise_insertionSort _ _) ?_
  refine ((List.perm_insertionSort (· ≤ ·) (stamps u t ++ [middle ι])).filter
    (fun z => z.label.isSome)).trans ?_
  rw [List.filter_append]
  change (marked (stamps u t) ++ []).Perm _
  rw [marked_stamps,List.append_nil]
  exact (List.perm_insertionSort _ _).symm

theorem marked_length (u : Row (Slot ι) n) (t : Row ℝ n) :
    (marked (stock (stamps u t))).length = n := by
  rw [marked_sorted,sorted_length,stamps,List.length_ofFn]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
