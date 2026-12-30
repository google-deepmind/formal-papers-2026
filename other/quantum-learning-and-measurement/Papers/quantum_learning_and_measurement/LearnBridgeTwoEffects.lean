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

public import Papers.quantum_learning_and_measurement.LearnBridgePolicyObservation
public import Mathlib.Analysis.InnerProductSpace.Abs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completing one acceptance effect to a two-outcome POVM
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
namespace Readout


variable [CompleteSpace H] {P : Op H}

open scoped Classical in
theorem assign_add {V : Type*} [AddCommMonoid V] [TopologicalSpace V] (x : V)
    {Ω : Type*} (y : Ω) (f : ℕ → Set Ω) (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun n => if y ∈ f n then x else 0) (if y ∈ ⋃ i, f i then x else 0) := by
  by_cases h : y ∈ ⋃ i, f i
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    have he (j) (hj : j ≠ i) : (if y ∈ f j then x else 0) = 0 :=
      ite_eq_right (fun hy => Set.disjoint_left.mp (hd hj) hy hi)
    have hh := hasSum_single (f := fun n => if y ∈ f n then x else 0) i he
    rwa [ite_eq_left hi] at hh
  have hh (i) : y ∉ f i := fun hi => h (Set.mem_iUnion_of_mem i hi)
  simpa only [ite_eq_right h,ite_eq_right (hh _)] using
    (hasSum_zero (α := V) (β := ℕ))

open scoped Classical in
/-- `chosen` is given by `(if true ∈ s then P else 0) + (if false ∈ s then 1-P else 0)`. -/
def chosen (P : Op H) (s : Set Bool) :=
  (if true ∈ s then P else 0) + (if false ∈ s then 1-P else 0)

omit [CompleteSpace H] in
open scoped Classical in
theorem chosen_pos (hp : 0 ≤ P) (hq : P ≤ 1) (s : Set Bool) :
    0 ≤ chosen P s := by
  have h := sub_nonneg.mpr hq
  rw [chosen]
  refine add_nonneg ?_ ?_ <;> split <;> first | assumption | exact le_rfl

open scoped Classical in
theorem sqrt_effect (hp : 0 ≤ P) : effect (CFC.sqrt P) = P := by
  have hh : IsSelfAdjoint (CFC.sqrt P) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint
  rw [effect,hh.adjoint_eq]
  exact CFC.sqrt_mul_sqrt_self _ hp

open scoped Classical in
/-- `two` in completing one acceptance effect to a two-outcome POVM. -/
def two (hp : 0 ≤ P) (hq : P ≤ 1) : Detector Bool H H where
  branch s := CFC.sqrt (chosen P s)
  empty := by rw [sqrt_effect (chosen_pos hp hq _)]; simp [chosen]
  total := by rw [sqrt_effect (chosen_pos hp hq _)]; simp [chosen]
  additive f _ hd := by
    simp_rw [sqrt_effect (chosen_pos hp hq _)]
    exact (assign_add P true f hd).add (assign_add (1-P) false f hd)

open scoped Classical in
theorem two_effect (hp : 0 ≤ P) (hq : P ≤ 1) :
    effect ((two hp hq).branch {true}) = P := by
  rw [two]
  exact (sqrt_effect (chosen_pos hp hq _)).trans (by simp [chosen])


end Readout
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
