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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickVanishing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive Choi measures during the exposure and the complete collected law
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex
    small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}
    {l r : ℝ} [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
    {v : Hold ι H}

open scoped Classical in
theorem Tree.choi [Nontrivial H] (hl : l ≤ b) (hr : b ≤ r) (S : Program ι H)
    (C : Control.Feedback.Choi.Process Y I H) (K : X → Kernel Y Ω)
    (tail : ∀ y, Tree D A r b ((v.advance S l b).push (C.stack y)) (fun x => K x y)) :
    Tree D A r l v (fun x => K x ∘ₘ C.reference) :=
  .branch hl hr v S C.instrument K tail

open scoped Classical in
/-- `Recorded` in positive Choi measures during the exposure and the complete collected law. -/
def Recorded (G : ℝ) (D : X → Spectrum ι M) (μ : X → Measure Ω) :=
  (∀ x, IsProbabilityMeasure (μ x)) ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (A : Budget ι G) (u : H), ‖u‖ = 1 ∧ Tree D A 1 0 (Hold.start u) μ

open scoped Classical in
theorem final_record (h : Observed G D μ) : Recorded G D μ := by
  obtain ⟨hp,H,F,nH,iH,cH,fH,nF,iF,cF,R,L,hu,he⟩ := h
  let A : Budget ι G := ⟨R.strength,R.nonneg,R.total⟩
  refine ⟨hp,H,nH,iH,cH,fH,A,R.input,hu,.endAt zero_le_one _ (program R) L
    (fun _ => inferInstance) (fun x s hs => ?_)⟩
  rw [he _ _ hs]
  exact (receiver_value A (D x) (R.observeEvent (L.branch s) (L.small hs)) (L.branch s)
    rfl rfl).symm

open scoped Classical in
theorem Recorded.vanishing (h : Recorded G D μ) : Vanishing μ := by
  obtain ⟨-,H,nH,iH,cH,fH,A,u,-,ht⟩ := h
  exact ht.vanishing

open scoped Classical in
theorem Recorded.event (h : Recorded G D μ) (x y : X) {s : Set Ω} (hs : MeasurableSet s) :
    |(μ x).real s - (μ y).real s| ≤ eventDistance G (D x) (D y) := by
  obtain ⟨-,H,nH,iH,cH,fH,A,u,hu,ht⟩ := h
  exact ht.event hu x y hs

open scoped Classical in
theorem Recorded.four {p : ℕ} {e : ℝ} (h : Recorded G D μ) {x y : X}
    (hq : (D x).Close (D y) p e) (hp : 1 ≤ p) (he : 0 ≤ e)
    {s : Set Ω} (hs : MeasurableSet s) :
    |(μ x).real s - (μ y).real s| ≤ Receiver.scale p M G * e :=
  (h.event x y hs).trans (event_four G hq hp he)


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
