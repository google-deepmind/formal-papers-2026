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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliSandwich

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary observations allowed by a finite Pauli control policy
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
variable (x y z : Z)

/-- Measured in arbitrary observations allowed by a finite Pauli control policy. -/
inductive Measured (M : Z → Device.{u} a) (r : ℝ) (d : ℕ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℕ → ℝ → (∀ x, Joint (M x).E (Q H)) → (Z → Measure Ω) → Prop
  | finish {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (hd : Module.finrank ℂ (Q H) ≤ d) {n : ℕ}
      {l : ℝ} (h : l ≤ r) (v : ∀ x, Joint (M x).E (Q H)) (S : Drive H)
      (B : Detector Ω (Q H) F) :
      Measured M r d n l v (fun x => B.localLaw (outgoing (M x).bath S.system l r (v x)))
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      (hd : Module.finrank ℂ (Q H) ≤ d) {n : ℕ}
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : ∀ x, Joint (M x).E (Q H))
      (S : Drive H) {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] (B : Instrument ν (Q H) (Q F)) (K : Z → Kernel Y Ω)
      (tail : ∀ y, Measured M r d n b (fun x => send (B.stack y)
        (outgoing (M x).bath S.system l b (v x))) (fun x => K x y)) :
      Measured M r d (n+1) l v (fun x => K x ∘ₘ ν)

/-- `Observed` in arbitrary observations allowed by a finite Pauli control policy. -/
def Observed (T : ℝ) (M : Z → Device.{u} a) (P : Z → Measure Ω) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (d n : ℕ) (u : Q H), ‖u‖ = 1 ∧
      Measured M T d n 0 (fun x => atom (M x).bath.e u) P

theorem Measured.enlarge (h : Measured M r d n l v μ) :
    Feedback.Tree M r l v μ := by
  induction h with
  | finish hd h v S B => exact .endAt h v S.system B
  | branch hd hl hr v S B K tail ih => exact .branch hl hr v S.system B K ih

theorem Observed.enlarge (h : Observed T M μ) : Feedback.Observed T M μ := by
  obtain ⟨H,hH,hI,hC,hF,d,n,u,hu,h⟩ := h
  exact ⟨Q H,_,_,_,inferInstance,u,hu,h.enlarge⟩

variable {J : Type} [Fintype J]

theorem Procedure.coin (h : Procedure M r d n l v P) (D : Cq.Test Ω I J) :
    Measured M r d n l v (fun x => D.coin (P x)) := by
  induction h with
  | finish hd h v S L ω =>
    simp_rw [Cq.Test.coin_release]
    exact .finish hd h v S (D.detector L ω)
  | branch hd hl hr v S B K hK tail ih =>
    simp_rw [Cq.Test.coin_mix]
    exact .branch hd hl hr v S B (fun x => D.kernel (hK x)) ih

theorem Physical.coin (h : Physical T M P) (D : Cq.Test Ω I J) :
    Observed T M (fun x => D.coin (P x)) := by
  obtain ⟨H,hH,hI,hC,hF,d,n,u,hu,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,d,n,u,hu,h.coin D⟩


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
