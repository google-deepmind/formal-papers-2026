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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickWord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Factorizing an actual system word on each pair of insertion regions
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)

/-- `stock` is given by `sorted (l ++ [middle ι])`. -/
def stock (l : List (Stamp ι)) := sorted (l ++ [middle ι])

theorem stock_length (l : List (Stamp ι)) : (stock l).length = l.length + 1 := by
  rw [stock,sorted_length,List.length_append]
  rfl

/-- `left` is given by `((R.product (l.take i)) * R.factor (some a) t).adjoint R.input`. -/
def left (l : List (Stamp ι)) (a : Slot ι) (i : ℕ) (t : ℝ) :=
  ((R.product (l.take i)) * R.factor (some a) t).adjoint R.input

/-- `right` is given by `(R.product (between l i j) * (R.factor (some a) t * R.product (l.drop
j))) R.input`. -/
def right (l : List (Stamp ι)) (a : Slot ι) (i j : ℕ) (t : ℝ) :=
  (R.product (between l i j) * (R.factor (some a) t * R.product (l.drop j))) R.input

omit [CompleteSpace H] in
theorem multiply {A B : Operator H} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

theorem applied {A : Operator H} (ha : ‖A‖ ≤ 1) : ‖A R.input‖ ≤ 1 :=
  (A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans R.initial)

theorem left_test (l : List (Stamp ι)) (a : Slot ι) (i : ℕ) :
    Test (region l a i) (R.left l a i) 1 := by
  refine ⟨region_measurable _ _ _,Set.inter_subset_left,?_,fun _t _ => R.applied ?_,zero_le_one⟩
  · exact (show Continuous (fun A : Operator H =>
      ((R.product (l.take i))*A).adjoint R.input) by fun_prop).comp_stronglyMeasurable
      (R.factor_strong (some a))
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact multiply (R.product_bound _) (R.factor_bound _ _)

theorem right_test (l : List (Stamp ι)) (a : Slot ι) (i j : ℕ) :
    Test (region l a j) (R.right l a i j) 1 := by
  refine ⟨region_measurable _ _ _,Set.inter_subset_left,?_,fun _t _ => R.applied ?_,zero_le_one⟩
  · exact (show Continuous (fun A : Operator H =>
      (R.product (between l i j) * (A * R.product (l.drop j))) R.input) by
          fun_prop).comp_stronglyMeasurable
      (R.factor_strong (some a))
  exact multiply (R.product_bound _) (multiply (R.factor_bound _ _) (R.product_bound _))

theorem factorize (l : List (Stamp ι)) (a b : Slot ι) (i j : ℕ)
    (ht : t ∈ region (stock l) a i) (hs : s ∈ region (stock l) b j)
    (horder : atTime a t ≤ atTime b s) :
    R.word (atTime a t :: atTime b s :: l) =
      inner ℂ (R.left (stock l) a i t) (R.right (stock l) b i j s) := by
  have h₁ : cut (atTime a t) (stock l) = i := ht.2
  have h₂ : cut (atTime b s) (stock l) = j := hs.2
  rw [← h₁,← h₂]
  simp only [word,List.cons_append,sorted_pair horder,value,product_append,
    product_cons,left,right,stock,ContinuousLinearMap.adjoint_inner_left]
  simp only [atTime]
  rfl


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
