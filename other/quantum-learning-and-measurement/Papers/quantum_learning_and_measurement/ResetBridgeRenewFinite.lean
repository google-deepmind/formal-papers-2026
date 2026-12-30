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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewSupply

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Dyadic Reuse.Records MeasureTheory

variable {A Ω α ι J : Type} [Fintype A] [DecidableEq A] [Fintype Ω] [Fintype ι]
  [Fintype α] [DecidableEq α] [Fintype J]
  {V : Submodule ℝ (Mat A)} {m : ℕ} {L : Set (List ℕ)}
  {U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ} {P : Ω → Mat A → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {β : Y → Type} [∀ y, Fintype (β y)] [∀ y, DecidableEq (β y)]
  {depth : Y → ℕ} {C : ∀ y, Operation (Fin (depth y) → A) (β y)}

/-- `Implemented` is given by `∀ X : Mat A → Mat α, Stopped V id Ω L X (fun i e => U i e (X e))`.
-/
def Implemented (V : Submodule ℝ (Mat A)) (L : Set (List ℕ))
    (U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ) : Prop :=
  ∀ X : Mat A → Mat α, Stopped V id Ω L X (fun i e => U i e (X e))

theorem Implemented.process {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {C : ∀ i, Operation α (B i)} {W : ∀ i, Ω → Mat A → Mat (B i) →ₗ[ℝ] ℝ}
    (hc : Complete C) (h : ∀ i, Implemented V L (W i)) :
    Implemented V L (collapse C W) := by
  intro X
  have he := Stopped.process (F := L) (X := X)
    (P := fun i y e => W i y e ((C i).push (X e))) hc
    (fun i => h i ((C i).push ∘ X))
  simpa only [collapse,LinearMap.sum_apply,LinearMap.comp_apply,marginal] using! he

variable {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {d : ι → ℕ} {K : ∀ i, Operation (Fin (d i) → A) (B i)}
  {W T : ∀ i, Ω → Mat A → Mat (α × B i) →ₗ[ℝ] ℝ}

theorem Implemented.offer (hc : Valid V d K) (hl : ∀ i, (Declared.after L (d i)).Nonempty)
    (h : ∀ i, Implemented V (Declared.after L (d i)) (W i)) :
    Implemented V L (combine d K W) := by
  intro X
  have he := Stopped.step (F := L) (X := X)
    (P := fun i y e => W i y e (X e ⊗ₖ output d K id i e)) hc hl
    (fun i => h i (fun e => X e ⊗ₖ output d K id i e))
  simpa only [combine,LinearMap.sum_apply,LinearMap.comp_apply,marginal] using! he

omit [Fintype α] [DecidableEq α] [DecidableEq A] [Fintype Ω] [∀ i, DecidableEq (B i)] in
omit [∀ i, Fintype (B i)] in
lemma combine_agree [∀ i, Finite (B i)] (X : Mat A) (h : ∀ i ω, W i ω X = T i ω X) (ω : Ω) :
    combine d K W ω X = combine d K T ω X := by
  let _ : ∀ i, Fintype (B i) := fun i => Fintype.ofFinite (B i)
  unfold combine
  simp only [h]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
