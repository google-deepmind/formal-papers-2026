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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqGaussian

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Gaussian receiver with fixed finite memory and depth for the whole policy
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

/-- Procedure in gaussian receiver with fixed finite memory and depth for the whole policy. -/
inductive Procedure (D : X → Spectrum ι M) (A : Budget ι G) (r : ℝ) (d : ℕ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℕ → ℝ → (∀ x, Joint (Space (D x).Space) H) → (X → State Ω I) → Prop
  | finish {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      (hd : Module.finrank ℂ H ≤ d) {n : ℕ} {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (Space (D x).Space)
          H) (S : Program ι H)
      (L : Post H I) (ω : Ω) :
      Procedure D A r d n l v (fun x => release L ω (transit A (D x) S l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      (hd : Module.finrank ℂ H ≤ d) {n : ℕ} {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x,
          Joint (Space (D x).Space) H)
      (S : Program ι H) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (B : Instrument ν H F) (K : X → Y → State Ω I)
      (hK : ∀ x, State.Bundle ν (K x))
      (tail : ∀ y, Procedure D A r d n b (fun x => send (B.stack y)
        (transit A (D x) S l b (v x))) (fun x => K x y)) :
      Procedure D A r d (n+1) l v (fun x => (hK x).mix)

/-- `Physical` in gaussian receiver with fixed finite memory and depth for the whole policy. -/
def Physical (G : ℝ) (D : X → Spectrum ι M) (Q : X → State Ω I) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (A : Budget ι G) (d n : ℕ) (u : H), ‖u‖ = 1 ∧
      Fintype.card I ≤ d ∧ Procedure D A 1 d n 0 (fun x => atom (vacuum (D x).Space) u) Q


theorem Procedure.enlarge (h : Procedure D A r d n l v Q) :
    Control.Cq.Field.Procedure D A r l v Q := by
  induction h with
  | finish hd h v S L ω => exact .finish h v S L ω
  | branch hd hl hr v S B K hK tail ih => exact .branch hl hr v S B K hK ih

theorem Physical.enlarge (h : Physical G D Q) : Control.Cq.Field.Physical G D Q := by
  obtain ⟨H,hH,hI,hC,hF,A,d,n,u,hu,_,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,A,u,hu,h.enlarge⟩


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
