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

public import Papers.quantum_learning_and_measurement.LearnBridgeInstrumentDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive feedback records within a single exposure

A branch carries the actual unnormalized post-instrument vector.  The kernel of
future outputs can depend on the entire observed history.  The outcome space,
future dimensions and intervention times may vary at each node.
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
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter ProbabilityTheory Calibration
open scoped Topology
universe u
variable {X : Type*} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {M : X → Device.{u} a} {ν : Measure Y} {μ : X → Measure Ω}
  {l b r : ℝ}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  [CompleteSpace G] [FiniteDimensional ℂ G]
  {v : ∀ x, Joint (M x).E H}

/-- Tree in adaptive feedback records within a single exposure. -/
inductive Tree (M : X → Device.{u} a) (r : ℝ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℝ → (∀ x, Joint (M x).E H) → (X → Measure Ω) → Prop
  | endAt {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (M x).E H) (S : Bath H 1) (D : Detector Ω H G) :
      Tree M r l v (fun x => D.localLaw (outgoing (M x).bath S l r (v x)))
  | branch {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup G]
      [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (M x).E H)
      (S : Bath H 1) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (I : Instrument ν H G) (K : X → Kernel Y Ω)
      (tail : ∀ y, Tree M r b (fun x => send (I.stack y)
        (outgoing (M x).bath S l b (v x))) (fun x => K x y)) :
      Tree M r l v (fun x => K x ∘ₘ ν)

theorem comp_apply (K : Kernel Y Ω) (ν : Measure Y) {s : Set Ω} (hs : MeasurableSet s) :
    (K ∘ₘ ν) s = ∫⁻ y, K y s ∂ν :=
  Measure.bind_apply hs K.measurable.aemeasurable

namespace Tree

theorem mass (h : Tree M r l v μ) (x : X) :
    μ x Set.univ = ENNReal.ofReal (‖v x‖^2) := by
  induction h with
  | endAt h v S D =>
    rw [Detector.local_univ,outgoing_norm _ _ h]
  | branch hl hr v S I K tail ih =>
    rw [comp_apply _ _ MeasurableSet.univ]
    simp_rw [ih]
    rw [I.mass_nn,outgoing_norm _ _ hl]

theorem finite (h : Tree M r l v μ) (x : X) : IsFiniteMeasure (μ x) where
  measure_univ_lt_top := by rw [h.mass]; exact ENNReal.ofReal_lt_top


end Tree
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
