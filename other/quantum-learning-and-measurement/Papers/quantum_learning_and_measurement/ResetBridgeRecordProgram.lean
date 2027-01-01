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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordFinite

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

/-- `Integrated` is given by `∀ i e, e ∈ D → ∀ X, Integrable (fun y => W y i e ((C y).push X)) μ ∧
(∫ y, W y i e ((C y).push X) ∂μ) = U i e X`. -/
def Integrated (D : Set E) (μ : Measure Y) (C : ∀ y, Operation α (A y))
    (W : ∀ y, Ω → E → Mat (A y) →ₗ[ℝ] ℝ) (U : Ω → E → Mat α →ₗ[ℝ] ℝ) : Prop :=
  ∀ i e, e ∈ D → ∀ X, Integrable (fun y => W y i e ((C y).push X)) μ ∧
    (∫ y, W y i e ((C y).push X) ∂μ) = U i e X

/-- Program in the companion construction. -/
inductive Program (B : Declared.Blocks I E) (D : Set E) (Ω : Type) [Fintype Ω] :
    Set (List I) → {α : Type} → [Fintype α] → [DecidableEq α] →
      (Ω → E → Mat α →ₗ[ℝ] ℝ) → Prop
  | read {α : Type} [Fintype α] [DecidableEq α] {S : Set (List I)}
      {H : Ω → Mat α} (hs : [] ∈ S) (hh : POVM H) :
      Program B D Ω S (fun i _ => pairMap (H i))
  | next {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {R : E → Mat β} {W : Ω → E → Mat (α × β) →ₗ[ℝ] ℝ}
      (i : I) (hr : B i β R) (h : Program B D Ω (Declared.after S i) W) :
      Program B D Ω S (fun i e => (W i e).comp (attach (R e)))
  | split {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {S : Set (List I)} {C : ∀ i, Operation α (A i)}
      {W : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ}
      (hc : Complete C) (h : ∀ i, Program B D Ω S (W i)) :
      Program B D Ω S (collapse C W)
  | record {α Y : Type} [Fintype α] [DecidableEq α] [MeasurableSpace Y]
      {μ : Measure Y} [IsProbabilityMeasure μ] {A : Y → Type}
      [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
      {S : Set (List I)} {C : ∀ y, Operation α (A y)}
      {W : ∀ y, Ω → E → Mat (A y) →ₗ[ℝ] ℝ} {U : Ω → E → Mat α →ₗ[ℝ] ℝ}
      (hc : Density μ C) (hw : Integrated D μ C W U)
      (h : ∀ y, Program B D Ω S (W y)) : Program B D Ω S U

theorem program_of_protocol {X : E → Mat α} (h : Declared.Protocol B Ω S X P) (D : Set E) :
    ∃ W, Program B D Ω S W ∧ ∀ i e, W i e (X e) = P i e := by
  induction h with
  | measure _ hs hh => exact ⟨_,.read hs hh,fun _ _ => rfl⟩
  | step i hr _ ih =>
    obtain ⟨W,hw,he⟩ := ih
    exact ⟨_,.next i hr hw,he⟩
  | process hc _ ih =>
    choose W hw he using ih
    refine ⟨_,.split hc hw,fun i e => ?_⟩
    rw [collapse,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => he j i e

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
