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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockStored

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive physical experiments with actual unnormalized branch vectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack
    small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)

variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {μ : X → Measure Ω} {ν : Measure Y}
    {v : Hold ι H} {V : ∀ x, Joint (Space (D x).Space) H} {A}
open ProbabilityTheory
variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
open QuantumLearning.Control.Feedback (comp_apply)

/-- Exposure in adaptive physical experiments with actual unnormalized branch vectors. -/
inductive Exposure (D : X → Spectrum ι M) (A : Budget ι G) (r : ℝ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℝ → (∀ x, Joint (Space (D x).Space) H) → (X → Measure Ω) → Prop
  | endAt {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (Space (D x).Space) H) (S : Program ι H) (B : Detector Ω
          H F) :
      Exposure D A r l v (fun x => B.localLaw (transit A (D x) S l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (Space (D x).Space) H)
      (S : Program ι H) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (I : Instrument ν H F) (K : X → Kernel Y Ω)
      (tail : ∀ y, Exposure D A r b (fun x => send (I.stack y)
        (transit A (D x) S l b (v x))) (fun x => K x y)) :
      Exposure D A r l v (fun x => K x ∘ₘ ν)


theorem Exposure.mass (h : Exposure D A r t V μ) (ht : 0 ≤ t) (x : X) :
    μ x Set.univ = ENNReal.ofReal (‖V x‖^2) := by
  induction h with
  | endAt h v S B =>
    rw [Detector.local_univ,transit_norm _ _ _ ht (ht.trans h)]
  | branch hl hr v S I K tail ih =>
    rw [comp_apply _ _ MeasurableSet.univ]
    simp_rw [fun y => ih y (ht.trans hl)]
    rw [I.mass_nn,transit_norm _ _ _ ht (ht.trans hl)]

theorem Exposure.finite (h : Exposure D A r t V μ) (ht : 0 ≤ t) (x : X) :
    IsFiniteMeasure (μ x) where
  measure_univ_lt_top := by rw [h.mass ht]; exact ENNReal.ofReal_lt_top


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
