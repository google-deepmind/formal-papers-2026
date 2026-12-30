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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqRelease

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive bounded exposures returning classical records and quantum systems
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Feedback (Instrument outgoing outgoing_norm)
open Joint (atom atom_norm)
universe u
variable {X : Type*} {a T l b r : ℝ}
    {M : X → Device.{u} a}
    {v : ∀ x, Joint (M x).E H}
    {Q : X → State Ω I}

/-- Procedure in adaptive bounded exposures returning classical records and quantum systems. -/
inductive Procedure (M : X → Device.{u} a) (r : ℝ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℝ → (∀ x, Joint (M x).E H) → (X → State Ω I) → Prop
  | finish {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (M x).E H) (S : Bath H 1)
      (L : Post H I) (ω : Ω) :
      Procedure M r l v (fun x => release L ω (outgoing (M x).bath S l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (M x).E H)
      (S : Bath H 1) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (B : Instrument ν H F) (K : X → Y → State Ω I)
      (hK : ∀ x, State.Bundle ν (K x))
      (tail : ∀ y, Procedure M r b (fun x => send (B.stack y)
        (outgoing (M x).bath S l b (v x))) (fun x => K x y)) :
      Procedure M r l v (fun x => (hK x).mix)

namespace Procedure

theorem total (h : Procedure M r l v Q) (x : X) : (Q x).total = ‖v x‖^2 := by
  induction h with
  | finish h v S L ω => rw [release_total,outgoing_norm _ _ h]
  | branch hl hr v S B K hK tail ih =>
    rw [State.Bundle.mix_total]
    simp_rw [ih]
    rw [B.mass,outgoing_norm _ _ hl]

theorem coin (h : Procedure M r l v Q) (D : Test Ω I J) :
    Feedback.Tree M r l v (fun x => D.coin (Q x)) := by
  induction h with
  | finish h v S L ω =>
    simp_rw [Test.coin_release]
    exact .endAt h v S (D.detector L ω)
  | branch hl hr v S B K hK tail ih =>
    simp_rw [Test.coin_mix]
    exact .branch hl hr v S B (fun x => D.kernel (hK x)) ih

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ H] in
theorem bundle {v : ∀ x, Joint (M x).E H} {l b : ℝ} (S : Bath H 1)
    (B : Instrument ν H F) (K : X → Y → State Ω I)
    (hm : ∀ x s, MeasurableSet s → StronglyMeasurable fun y => (K x y).op s)
    (tail : ∀ y, Procedure M r b (fun x => send (B.stack y)
      (outgoing (M x).bath S l b (v x))) (fun x => K x y)) (x : X) :
    State.Bundle ν (K x) := by
  refine ⟨hm x,?_⟩
  simp_rw [fun y => (tail y).total x]
  exact B.mass_integrable _


end Procedure
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
