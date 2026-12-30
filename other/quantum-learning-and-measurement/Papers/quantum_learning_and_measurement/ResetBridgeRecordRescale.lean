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

public import Papers.quantum_learning_and_measurement.ResetBridgePortReturn
public import Papers.quantum_learning_and_measurement.BlockCubature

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

/-- `rescale` is given by `⟨C.aux,C.finite,fun j => √r • C.op j⟩`. -/
def rescale (r : ℝ) (C : Operation α β) : Operation α β :=
  ⟨C.aux,C.finite,fun j => √r • C.op j⟩

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma rescale_push {r : ℝ} (hr : 0 ≤ r) (C : Operation α β) (X : Mat α) :
    (rescale r C).push X = r • C.push X := by
  simp only [Operation.push,rescale,Matrix.smul_mul,Matrix.mul_smul,
    conjTranspose_smul, star_trivial,smul_smul,Real.mul_self_sqrt hr,Finset.smul_sum]
  rfl

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma rescale_pull {r : ℝ} (hr : 0 ≤ r) (C : Operation α β) (H : Mat β) :
    (rescale r C).pull H = r • C.pull H := by
  simp only [Operation.pull,rescale,Matrix.smul_mul,Matrix.mul_smul,
    conjTranspose_smul,star_trivial,smul_smul,Real.mul_self_sqrt hr,Finset.smul_sum]
  rfl

/-- Fields of `Density` for the companion construction: `integrable`, `complete`. -/
structure Density (μ : Measure Y) {A : Y → Type} [∀ y, Fintype (A y)]
    [∀ y, DecidableEq (A y)] (C : ∀ y, Operation α (A y)) : Prop where
  /-- `Density.integrable` has type `Integrable (fun y => (C y).pull 1) μ`. -/
  integrable : Integrable (fun y => (C y).pull 1) μ
  /-- `Density.complete` has type `(∫ y, (C y).pull 1 ∂μ) = 1`. -/
  complete : (∫ y, (C y).pull 1 ∂μ) = 1

omit [Fintype ι] in
theorem Density.selected [Finite ι] (h : Density μ C) {q : Y → ι → ℝ}
    (hq : ∀ i, Integrable (fun y => q y i) μ) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      Complete (fun i => rescale (w i) (C (b i))) ∧
      ∀ i, ∑ j, w j * q (b j) i = ∫ y, q y i ∂μ := by
  let _ := Fintype.ofFinite ι
  obtain ⟨k,b,w,hw,hc,he⟩ := Block.Cubature.simultaneous h.integrable hq
  refine ⟨k,b,w,hw,?_,he⟩
  simp only [Complete,rescale_pull (hw _),hc,h.complete]

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
