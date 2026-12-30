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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordSpan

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

/-- Fields of `Kernel` for the companion construction: `law`, `slot`, `count`, `silent`. -/
structure Kernel (V : Submodule ℝ (Mat n)) (μ : Measure Y)
    (G : Batch n k → Y → ℝ) (c : Y → ℕ) : Prop where
  /-- `Kernel.law` in the companion construction. -/
  law : ∀ T, (∀ i, proc V (T i)) → (∀ y, 0 ≤ G T y) ∧ Integrable (G T) μ ∧
    (∫ y, G T y ∂μ) = 1
  /-- `Kernel.slot` has type `∀ y, SlotLinear (fun T => G T y)`. -/
  slot : ∀ y, SlotLinear (fun T => G T y)
  /-- `Kernel.count` has type `∀ y, c y ≤ k`. -/
  count : ∀ y, c y ≤ k
  /-- `Kernel.silent` in the companion construction. -/
  silent : ∀ T S, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
    ∀ y, (∀ i : Fin k, i.val < c y → T i = S i) → G T y = G S y

/-- `restrictLaw` is given by `w i * G T (f i)`. -/
def restrictLaw (G : Batch n k → Y → ℝ) (f : ι → Y) (w : ι → ℝ) (T : Batch n k) (i : ι) :=
  w i * G T (f i)

omit [Fintype n] [Nonempty n] [Fintype ι] [IsProbabilityMeasure μ] in
lemma Kernel.slot_at (h : Kernel V μ G c) (f : ι → Y) (w : ι → ℝ)
    (T : Batch n k) (m : Fin k) (i : ι) :
    ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ X, restrictLaw G f w (Function.update T m X) i = L X := by
  obtain ⟨L,hL⟩ := h.slot (f i) T m
  exact ⟨w i • L,fun X => congrArg (w i * ·) (hL X)⟩

omit [Fintype n] [Nonempty n] [IsProbabilityMeasure μ] in
lemma Kernel.slot_sum (h : Kernel V μ G c) (f : ι → Y) (w : ι → ℝ) :
    SlotLinear (fun T => ∑ i, restrictLaw G f w T i) := by
  intro T m
  choose L hL using h.slot_at f w T m
  exact ⟨∑ i, L i,fun X => by rw [LinearMap.sum_apply];exact Finset.sum_congr rfl fun i _ => hL i X⟩

omit [Fintype n] [Nonempty n] [IsProbabilityMeasure μ] [Fintype J] in
theorem Kernel.packet (h : Kernel V μ G c) {f : ι → Y} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {F : J → Mat n} (hs : SpanTests V F) (hn : ∀ b : Fin k → J,
      ∑ i, w i * G (F ∘ b) (f i) = 1) :
    Packet V (restrictLaw G f w) (c ∘ f) := by
  refine ⟨fun T hT => ⟨fun i => mul_nonneg (hw i) ((h.law _ hT).1 _),
    hs.extend (h.slot_sum f w) hn T hT⟩,h.slot_at f w,fun i => h.count (f i),?_⟩
  intro T S hT hS i he
  exact congrArg (w i * ·) (h.silent T S hT hS _ he)

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
