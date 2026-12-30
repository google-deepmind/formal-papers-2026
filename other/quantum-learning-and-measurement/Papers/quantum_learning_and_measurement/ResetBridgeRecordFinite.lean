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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRescale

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

/-- `attach` in the companion construction. -/
def attach (Y : Mat β) : Mat α →ₗ[ℝ] Mat (α × β) where
  toFun X := X ⊗ₖ Y
  map_add' X Z := Matrix.add_kronecker X Z Y
  map_smul' c X := Matrix.smul_kronecker c X Y

/-- `FiniteProgram` is given by `∀ X : E → Mat α, Declared.Protocol B Ω S X (fun i e => U i e (X
e))`. -/
def FiniteProgram (B : Declared.Blocks I E) (S : Set (List I))
    (U : Ω → E → Mat α →ₗ[ℝ] ℝ) : Prop :=
  ∀ X : E → Mat α, Declared.Protocol B Ω S X (fun i e => U i e (X e))

theorem measurement (B : Declared.Blocks I E) (hs : [] ∈ S) {H : Ω → Mat α} (hh : POVM H) :
    FiniteProgram B S (fun i _ => pairMap (H i)) :=
  fun X => .measure X hs hh

theorem FiniteProgram.step {i : I} {R : E → Mat β} (hr : B i β R)
    {W : Ω → E → Mat (α × β) →ₗ[ℝ] ℝ} (h : FiniteProgram B (Declared.after S i) W) :
    FiniteProgram B S (fun y e => (W y e).comp (attach (R e))) :=
  fun X => .step i hr (h (fun e => X e ⊗ₖ R e))

/-- `collapse` is given by `∑ i, (W i ω e).comp (C i).map`. -/
def collapse {A : ι → Type} (C : ∀ i, Operation α (A i))
    (W : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ) (ω : Ω) (e : E) :=
  ∑ i, (W i ω e).comp (C i).map

theorem FiniteProgram.process {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {C : ∀ i, Operation α (A i)} {W : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ}
    (hc : Complete C) (h : ∀ i, FiniteProgram B S (W i)) :
    FiniteProgram B S (collapse C W) := by
  intro X
  have he := Declared.Protocol.process (S := S) (X := X)
    (P := fun i y e => W i y e ((C i).push (X e))) hc
    (fun i => h i ((C i).push ∘ X))
  simpa only [collapse,LinearMap.sum_apply,LinearMap.comp_apply,marginal] using! he

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
