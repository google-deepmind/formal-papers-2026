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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabMeasurement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical readout using four accessible levels with no intermediate observation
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

open Boson (strong_vacuum)
open Wick.Readout (vector_norm)

/-- `Short` has type `Prop` in physical readout using four accessible levels with no intermediate
observation. -/
def Short (G : ℝ) (D : X → Spectrum ι M) (μ : X → Measure Ω) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (A : Budget ι G) (u : H), ‖u‖ = 1 ∧
      Measured D A 1 4 0 0 (fun x => atom (vacuum (D x).Space) u) μ

theorem Short.observed (h : Short G D μ) : Observed G D μ := by
  obtain ⟨H,hH,hI,hC,hF,A,u,hu,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,A,4,0,u,hu,h⟩

theorem Short.terminal (D : X → Spectrum ι M) (R : Receiver ι H G) (hi : ‖R.input‖ = 1)
    (B : Detector Ω H H) (hd : Module.finrank ℂ H ≤ 4) :
    Short G D (fun x => B.localLaw (prepared (D x) R)) := by
  let A : Budget ι G := ⟨R.strength,R.nonneg,R.total⟩
  let S : Program ι H := ⟨R.field,R.strong,R.hermitian,R.small⟩
  have he (x : X) : prepared (D x) R =
      transit A (D x) S 0 1 (atom (vacuum (D x).Space) R.input) := by
    rw [transit,Boson.Tower.travel_full]
    exact tendsto_nhds_unique (strong_vacuum _ R)
      ((Boson.spectral (D x) (Boson.blank A S)).converges zero_le_one _)
  simp_rw [he]
  exact ⟨H,_,_,_,inferInstance,A,R.input,hi,.endAt hd zero_le_one _ S B⟩

theorem Short.setup {α : Type} [Fintype α] [DecidableEq α] (D : X → Spectrum ι M)
    (S : Setup ι α G) (hd : Fintype.card α ≤ 4) : Short G D (fun x => S.reports (D x)) := by
  have hi : ‖S.receiver.input‖ = 1 := vector_norm S.prepared
  have he (x : X) : S.reports (D x) = S.detector.localLaw (prepared (D x) S.receiver) := by
    have := Boson.detector_prob (D x) S.receiver S.detector hi
    refine Measure.ext fun s hs =>
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    exact (S.reports_event (D x) s hs).trans
      (Boson.detector_apply (D x) S.receiver S.detector hs).symm
  simp_rw [he]
  exact terminal D S.receiver hi _ (by simpa only [Levels,finrank_euclideanSpace])


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
