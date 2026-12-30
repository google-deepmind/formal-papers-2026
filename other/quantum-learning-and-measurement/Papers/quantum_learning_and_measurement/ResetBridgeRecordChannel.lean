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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}
open QuantumLearning.CombFactor
variable {K : Mat (β × α)} {O : Operation α β}

/-- `back` in the companion construction. -/
def back (H : Mat β) : Mat (β × α) →ₗ[ℂ] Mat α where
  toFun K := Matrix.of (fun x y => ∑ j, ∑ i, H i j * K (i,x) (j,y))
  map_add' K L := by
    ext x y
    simp only [of_apply,Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c K := by
    ext x y
    simp only [of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- `forward` in the companion construction. -/
def forward (X : Mat α) : Mat (β × α) →ₗ[ℂ] Mat β where
  toFun K := Matrix.of (fun i j => ∑ y, ∑ x, X x y * K (j,y) (i,x))
  map_add' K L := by
    ext x y
    simp only [of_apply,Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c K := by
    ext x y
    simp only [of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq α] [Fintype α] [DecidableEq β] in
theorem back_identity (C : Operation α β) (H : Mat β) :
    back H (dualChoi C) = C.pull H := by
  ext x y
  simp only [back, LinearMap.coe_mk,AddHom.coe_mk,of_apply,dualChoi_apply,
    Operation.pull, Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := C.aux))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem forward_identity (C : Operation α β) (X : Mat α) :
    forward X (dualChoi C) = C.push X := by
  ext i j
  simp only [forward, LinearMap.coe_mk,AddHom.coe_mk,of_apply,dualChoi_apply,
    Operation.push, Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := C.aux))]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
