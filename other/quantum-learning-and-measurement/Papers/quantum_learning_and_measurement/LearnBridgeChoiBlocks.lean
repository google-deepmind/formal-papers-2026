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

public import Papers.quantum_learning_and_measurement.LearnBridgePositiveRadon

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choi form of a finite quantum instrument

The output matrix unit indexed by i,j is sent to block i,j of the Choi
operator. Thus all formulas use the adjoint-channel convention.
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
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi

/-- Abbreviation for `Stack (fun _ : ι => H)`. -/
abbrev Register (ι H : Type) := Stack (fun _ : ι => H)

/-- Abbreviation for `exitAt i`. -/
abbrev row (i : ι) : Register ι H →L[ℂ] H := exitAt i

/-- `block` is given by `(ContinuousLinearMap.compL ℂ H (Register ι H) H (row i)).comp
((ContinuousLinearMap.compL ℂ H (Register ι H) (Register ι H)).flip (row j).adjoint)`. -/
def block (i j : ι) : Op (Register ι H) →L[ℂ] Op H :=
  (ContinuousLinearMap.compL ℂ H (Register ι H) H (row i)).comp
    ((ContinuousLinearMap.compL ℂ H (Register ι H) (Register ι H)).flip (row j).adjoint)

/-- `sumBlocks` is given by `∑ i, block i i`. -/
def sumBlocks (ι : Type) [Fintype ι] : Op (Register ι H) →L[ℂ] Op H :=
  ∑ i, block i i

/-- `amplitude` is given by `A.comp (row i).adjoint`. -/
def amplitude (A : Op (Register ι H)) (i : ι) : H →L[ℂ] Register ι H :=
  A.comp (row i).adjoint

/-- `kraus` is given by `enter (amplitude A)`. -/
def kraus (A : Op (Register ι H)) : H →L[ℂ] Register ι (Register ι H) :=
  enter (amplitude A)

theorem block_effect (A : Op (Register ι H)) (i j : ι) :
    (amplitude A i).adjoint.comp (amplitude A j) = block (H := H) i j (effect A) := by
  simp only [amplitude,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]
  rfl

theorem stack_effect (A : Op (Register ι H)) :
    effect (kraus A) = sumBlocks (H := H) ι (effect A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    PiLp.inner_apply,sumBlocks,sum_apply,sum_apply,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← block_effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

variable {A : Op (Register ι H)}

theorem sumBlocks_pos (h : 0 ≤ A) : 0 ≤ sumBlocks (H := H) ι A := by
  rw [← sqrt_effect h,← stack_effect]
  exact (ContinuousLinearMap.isPositive_adjoint_comp_self _).nonneg


end Choi
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
