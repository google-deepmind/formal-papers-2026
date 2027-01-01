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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordSimultaneous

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
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

/-- `SpanTests` is given by `(∀ i, proc V (F i)) ∧ ∀ L : Mat n →ₗ[ℝ] ℝ, (∀ i, L (F i) = 1) → ∀ X,
proc V X → L X = 1`. -/
def SpanTests (V : Submodule ℝ (Mat n)) (F : ι → Mat n) : Prop :=
  (∀ i, proc V (F i)) ∧ ∀ L : Mat n →ₗ[ℝ] ℝ, (∀ i, L (F i) = 1) →
    ∀ X, proc V X → L X = 1

omit [Nonempty n] in
omit [Fintype n] in
theorem span_tests [Finite n] (V : Submodule ℝ (Mat n)) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Mat n), SpanTests V F := by
  let _ := Fintype.ofFinite n
  classical
  let W : Set (Mat n × ℝ) := {p | proc V p.1 ∧ p.2 = 1}
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent ℝ W
  let _ := hl.finite
  refine ⟨B,Fintype.ofFinite _,fun b => b.val.1,fun b => (hB b.prop).1,?_⟩
  intro L hL X hx
  let K : Mat n × ℝ →ₗ[ℝ] ℝ :=
    L.comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _
  have ht : Submodule.span ℝ W ≤ LinearMap.ker K := by
    rw [← he,Submodule.span_le]
    intro b hb
    change L b.1 - b.2 = 0
    rw [show b.2 = 1 from (hB hb).2,hL ⟨b,hb⟩]
    exact sub_self _
  have ha : (X,1) ∈ W := ⟨hx,rfl⟩
  exact sub_eq_zero.mp (show L X - 1 = 0 from ht (Submodule.subset_span ha))

/-- `SlotLinear` is given by `∀ M j, ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ X, T (Function.update M j X) = L X`.
-/
def SlotLinear (T : Batch n k → ℝ) : Prop :=
  ∀ M j, ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ X, T (Function.update M j X) = L X

omit [Fintype n] [Nonempty n] [Fintype ι] in
theorem SpanTests.extend {F : ι → Mat n} (h : SpanTests V F)
    {T : Batch n k → ℝ} (ht : SlotLinear T) (hf : ∀ b : Fin k → ι, T (F ∘ b) = 1)
    (M : Batch n k) (hm : ∀ i, proc V (M i)) : T M = 1 := by
  classical
  suffices hs : ∀ s : Finset (Fin k), ∀ S : Batch n k, (∀ i, proc V (S i)) →
      (∀ i, i ∉ s → ∃ j, F j = S i) → T S = 1 from
    hs Finset.univ M hm (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro S _ hh
    choose b hb using fun i => hh i (Finset.notMem_empty _)
    rw [← show F ∘ b = S from funext hb,hf]
  | @insert i s hi ih =>
    intro S hS hA
    obtain ⟨L,hL⟩ := ht S i
    have hh (j) : L (F j) = 1 := by
      rw [← hL]
      apply ih
      · intro m
        by_cases he : m = i
        · subst m
          rw [Function.update_self]
          exact h.1 j
        rw [Function.update_of_ne he]
        exact hS _
      intro m hm
      by_cases he : m = i
      · subst m
        exact ⟨j,by rw [Function.update_self]⟩
      rw [Function.update_of_ne he]
      exact hA m (by simp [he,hm])
    have he := hL (S i)
    rwa [Function.update_eq_self,h.2 L hh _ (hS i)] at he

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
