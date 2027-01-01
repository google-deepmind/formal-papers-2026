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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDistance
public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRawStage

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

/-- Abbreviation for `(i : Fin (m+1)) → Mat (Fin i.val → A)`. -/
abbrev Pages (m : ℕ) (A : Type) := (i : Fin (m+1)) → Mat (Fin i.val → A)

/-- `pages` is given by `fun i => tape i.val X`. -/
def pages (m : ℕ) (X : ℕ → Mat A) : Pages m A := fun i => tape i.val X

omit [Fintype A] in
theorem spanning [Finite A] (m : ℕ) (V : Submodule ℝ (Mat A)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → Mat A), (∀ j i, proc V (x j i)) ∧
      ∀ T : Pages m A →ₗ[ℝ] ℝ, (∀ j, T (pages m (x j)) = 1) →
      ∀ X, (∀ i, proc V (X i)) → T (pages m X) = 1 := by
  let _ := Fintype.ofFinite A
  classical
  let W : Set (Pages m A × ℝ) :=
    {p | ∃ X : ℕ → Mat A, (∀ i, proc V (X i)) ∧ p = (pages m X,1)}
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent ℝ W
  let _ := hl.finite
  choose x hx ha using fun b : B => (show ∃ X : ℕ → Mat A, (∀ i, proc V (X i)) ∧
    b.val = (pages m X,1) from hB b.prop)
  refine ⟨B,Fintype.ofFinite _,x,hx,?_⟩
  intro T hT X hX
  let K : Pages m A × ℝ →ₗ[ℝ] ℝ :=
    T.comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _
  have ht : Submodule.span ℝ W ≤ LinearMap.ker K := by
    rw [← he,Submodule.span_le]
    intro b hb
    rw [show b = _ from ha ⟨b,hb⟩]
    exact sub_eq_zero.mpr (hT ⟨b,hb⟩)
  have hp : (pages m X,1) ∈ W := ⟨X,hX,rfl⟩
  exact sub_eq_zero.mp (show T (pages m X) - 1 = 0 from ht (Submodule.subset_span hp))

/-- `checked` is given by `((C y).push (tape (depth y) X)).trace.re`. -/
def checked (depth : Y → ℕ) (C : ∀ y, Operation (Fin (depth y) → A) (β y))
    (X : ℕ → Mat A) (y : Y) := ((C y).push (tape (depth y) X)).trace.re

/-- `Normalized` is given by `∀ X : ℕ → Mat A, (∀ i, proc V (X i)) → Integrable (checked depth C
X) μ ∧ (∫ y, checked depth C X y ∂μ) = 1`. -/
def Normalized (V : Submodule ℝ (Mat A)) (μ : Measure Y) (depth : Y → ℕ)
    (C : ∀ y, Operation (Fin (depth y) → A) (β y)) :=
  ∀ X : ℕ → Mat A, (∀ i, proc V (X i)) →
    Integrable (checked depth C X) μ ∧ (∫ y, checked depth C X y ∂μ) = 1

omit [DecidableEq A] [MeasurableSpace Y] in
/-- `checkMap` is given by `(pairMap ((C y).pull 1)).comp (LinearMap.proj (⟨depth
y,Nat.lt_succ_of_le (hd y)⟩ : Fin (m+1)))`. -/
def checkMap (C : ∀ y, Operation (Fin (depth y) → A) (β y)) (hd : ∀ y, depth y ≤ m)
    (y : Y) : Pages m A →ₗ[ℝ] ℝ :=
  (pairMap ((C y).pull 1)).comp (LinearMap.proj (⟨depth y,Nat.lt_succ_of_le (hd y)⟩ : Fin (m+1)))

omit [DecidableEq A] [MeasurableSpace Y] in
lemma checkMap_eq (hd : ∀ y, depth y ≤ m) (X : ℕ → Mat A) (y : Y) :
    checkMap C hd y (pages m X) = checked depth C X y := by
  change rp ((C y).pull 1) (tape (depth y) X) = _
  exact congrArg Complex.re ((C y).trace_push _).symm

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
