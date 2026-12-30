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

public import Papers.quantum_learning_and_measurement.LearnBridgeProgramDilation
public import Papers.quantum_learning_and_measurement.LearnBridgeChoiFeedback

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conditional Wick probabilities along a measurable feedback tree

Weights at a node include all the preceding record densities. The final
conditional measures are specified by the complete time-ordered series.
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
/-- Tree in conditional Wick probabilities along a measurable feedback tree. -/
inductive Tree (D : X → Spectrum ι M) (A : Budget ι G) (r : ℝ) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    [CompleteSpace H] → [FiniteDimensional ℂ H] →
    ℝ → Hold ι H → (X → Measure Ω) → Prop
  | endAt {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      {l : ℝ} (h : l ≤ r) (v : Hold ι H) (S : Program ι H) (B : Detector Ω H F)
      {μ : X → Measure Ω} (hf : ∀ x, IsFiniteMeasure (μ x))
      (law : ∀ x s, MeasurableSet s →
        (μ x).real s = value A (D x) ((v.advance S l r).push (B.branch s))) :
      Tree D A r l v μ
  | branch {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      {l b : ℝ} (hl : l ≤ b) (hr : b ≤ r) (v : Hold ι H) (S : Program ι H)
      {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
      (I : Instrument ν H F) (K : X → Kernel Y Ω)
      (tail : ∀ y, Tree D A r b ((v.advance S l b).push (I.stack y)) (fun x => K x y)) :
      Tree D A r l v (fun x => K x ∘ₘ ν)

open scoped Classical in
/-- Fields of `Realized` for conditional Wick probabilities along a measurable feedback tree:
`finite`, `reduce`. -/
structure Realized (D : X → Spectrum ι M) (A : Budget ι G) (r l : ℝ) (v : Hold ι H)
    (μ : X → Measure Ω) : Prop where
  /-- `Realized.finite` has type `∀ x, IsFiniteMeasure (μ x)`. -/
  finite : ∀ x, IsFiniteMeasure (μ x)
  /-- `Realized.reduce` in conditional Wick probabilities along a measurable feedback tree. -/
  reduce : ∀ {J : Type} [Fintype J] (z : J → X) {s : Set Ω}, MeasurableSet s →
    ∃ W : Witness ι H, ∀ j, W.run A (D (z j)) l r v = (μ (z j)).real s

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
open scoped Classical in
theorem Realized.bound (h : Realized D A r l v μ) (x : X) :
    μ x Set.univ ≤ ENNReal.ofReal (v.cap^2 * Real.exp (Receiver.growth M G)) := by
  have := h.finite x
  obtain ⟨W,he⟩ := h.reduce (fun _ : Unit => x) MeasurableSet.univ
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ x) Set.univ)]
  exact ENNReal.ofReal_le_ofReal ((he ()).symm.trans_le (W.run_bound A (D x) l r v))

omit [FiniteDimensional ℂ F] in
open scoped Classical in
theorem Realized.branch_bound (S : Program ι H)
    (I : Instrument ν H F) (K : X → Kernel Y Ω)
    (h : ∀ y, Realized D A r b ((v.advance S l b).push (I.stack y)) (fun x => K x y))
    (x : X) (y : Y) :
    K x y Set.univ ≤ ENNReal.ofReal
      (I.weight y * (v.cap^2 * Real.exp (Receiver.growth M G))) := by
  refine ((h y).bound x).trans (ENNReal.ofReal_le_ofReal ?_)
  change (‖I.stack y‖ * v.cap)^2 * _ ≤ _
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Detector.opNorm_trace _ _) (by positivity)


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
