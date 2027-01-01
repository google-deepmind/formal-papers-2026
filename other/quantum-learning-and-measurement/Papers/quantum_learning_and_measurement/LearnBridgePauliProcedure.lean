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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliPlan
public import Papers.quantum_learning_and_measurement.LearnBridgeCqContinuous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive qubit exposures with a finite per-policy cap on interventions and dimension
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}

/-- Procedure in adaptive qubit exposures with a finite per-policy cap on interventions and
dimension. -/
inductive Procedure (M : Z → Device.{u} a) (r : ℝ) (d : ℕ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℕ → ℝ → (∀ x, Joint (M x).E (Q H)) → (Z → Cq.State Ω I) → Prop
  | finish {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      (hd : Module.finrank ℂ (Q H) ≤ d) {n : ℕ}
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (M x).E (Q H)) (S : Drive H)
      (L : Post (Q H) I) (ω : Ω) :
      Procedure M r d n l v (fun x => Cq.release L ω (outgoing (M x).bath S.system l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      (hd : Module.finrank ℂ (Q H) ≤ d) {n : ℕ}
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (M x).E (Q H))
      (S : Drive H) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (B : Instrument ν (Q H) (Q F)) (K : Z → Y → Cq.State Ω I)
      (hK : ∀ x, Cq.State.Bundle ν (K x))
      (tail : ∀ y, Procedure M r d n b (fun x => send (B.stack y)
        (outgoing (M x).bath S.system l b (v x))) (fun x => K x y)) :
      Procedure M r d (n+1) l v (fun x => (hK x).mix)

/-- `Physical` in adaptive qubit exposures with a finite per-policy cap on interventions and
dimension. -/
def Physical (T : ℝ) (M : Z → Device.{u} a) (P : Z → Cq.State Ω I) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (d n : ℕ) (u : Q H), ‖u‖ = 1 ∧
      Procedure M T d n 0 (fun x => atom (M x).bath.e u) P

theorem Procedure.enlarge (h : Procedure M r d n l v P) :
    Cq.Procedure M r l v P := by
  induction h with
  | finish hd h v S L ω => exact .finish h v S.system L ω
  | branch hd hl hr v S B K hK tail ih => exact .branch hl hr v S.system B K hK ih

theorem Physical.enlarge (h : Physical T M P) : Cq.Physical T M P := by
  obtain ⟨H,hH,hI,hC,hF,d,n,u,hu,h⟩ := h
  exact ⟨Q H,_,_,_,inferInstance,u,hu,h.enlarge⟩

theorem terminal (M : Z → Device.{u} a) (R : Drive H) (hT : 0 ≤ T) :
    Physical T M (fun x => Cq.release (Post.identity (Q H)) ()
      (Density.finalKet (M x) T R.system)) :=
  ⟨H,_,_,_,inferInstance,Module.finrank ℂ (Q H),0,R.input,R.unit,.finish le_rfl hT _ R _ _⟩


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
