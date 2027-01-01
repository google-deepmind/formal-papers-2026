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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabFit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ideal calibration with unrestricted measurement records and adaptive settings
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

open Calibration ProductTest Info
open Operational (Target clean real_record recover)
open Bands (Model)

variable {U V : Type} [Fintype U]
    {S R : Rule.{0, 0} X} {p s ε : ℝ} {B : BinaryDevice} {N k j : ℕ}
variable {O L : Type}

open scoped Classical in
/-- Plan in ideal calibration with unrestricted measurement records and adaptive settings. -/
inductive Plan (G : ℝ) (D : X → Spectrum ι M) (f : L → O → ℝ) :
    ℕ → ℕ → (X → L → ℝ) → Prop
  | bits {j N : ℕ} {K : X → L → ℝ} (P : Policy (BitTrial (receiver G D) clean) f j N K) : Plan G D
      f j N K
  | lottery {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      {j N : ℕ} (K : Y → X → L → ℝ)
      (hi : ∀ x i, Integrable (fun y => K y x i) ν)
      (tail : ∀ y, Plan G D f j N (K y)) :
      Plan G D f j N (fun x i => ∫ y, K y x i ∂ν)
  | trial {Y : Type} [MeasurableSpace Y] {μ : X → Measure Y}
      (h : Observed G D μ) {j N : ℕ} (K : Y → X → L → ℝ)
      (hi : ∀ x i, Integrable (fun y => K y x i) (μ x))
      (tail : ∀ y, Plan G D f j N (K y)) :
      Plan G D f (j+1) (N+1) (fun x i => ∫ y, K y x i ∂μ x)
  | cap {j N j' N' : ℕ} {K : X → L → ℝ}
      (hr : j ≤ j') (hn : N ≤ N') (h : Plan G D f j N K) : Plan G D f j' N' K


open scoped Classical in
theorem Plan.enlarge {f : L → O → ℝ} {K : X → L → ℝ} (h : Plan G D f j N K) :
    Operational.Plan G D f j N K := by
  induction h with
  | bits h => exact .bits (h.restrict id fun _ _ _ h => h.enlarge)
  | lottery ν K hi tail ih => exact .lottery ν K hi ih
  | trial h K hi tail ih => exact .trial h.enlarge K hi ih
  | cap hr hn h ih => exact .cap hr hn ih

open scoped Classical in
/-- `Ideal` is given by `∃ K, Plan G (Class ι M s) (fun P => accepted G ε P.val) j N K ∧ ∀ P, p ≤
K P P`. -/
def Ideal (ι : Type) [Fintype ι] (M s G ε p : ℝ) (j N : ℕ) :=
  ∃ K, Plan G (Class ι M s) (fun P => accepted G ε P.val) j N K ∧ ∀ P, p ≤ K P P

open scoped Classical in
theorem Solves.ideal (h : Solves ι M s G ε p clean j N) : Ideal ι M s G ε p j N := by
  obtain ⟨K,hK,hp⟩ := h
  exact ⟨K,.bits hK,hp⟩

open scoped Classical in
theorem Ideal.enlarge (h : Ideal ι M s G ε p j N) :
    Operational.Ideal ι M s G ε p j N := by
  obtain ⟨K,hK,hp⟩ := h
  rw [accepted_eq] at hK
  exact ⟨K,hK.enlarge,hp⟩


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
