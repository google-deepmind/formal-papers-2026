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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqExposure
public import Papers.quantum_learning_and_measurement.LearnBridgeDensityGaussian

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact Gaussian distance with arbitrary classical records and quantum outputs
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

namespace Field
open Feedback (Instrument)
open Joint (atom atom_norm)
open QuantumLearning.Stationary (Spectrum)
open QuantumLearning.Stationary.Wick (Receiver)
open QuantumLearning.Stationary.Wick.Readout (Budget)
open QuantumLearning.Stationary.Wick.During (Program Recorded)
open QuantumLearning.Stationary.Boson (Space vacuum transit transit_norm vacuum_norm Exposure
    Collected
  collected_iff prepared prepared_norm)
variable {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
open QuantumLearning.Stationary.Wick.During (operational operational_nonneg)
open QuantumLearning.Stationary.Boson (operational_exact strong_vacuum)
open QuantumLearning.Stationary

/-- `Physical` in exact Gaussian distance with arbitrary classical records and quantum outputs. -/
def Physical (G : ℝ) (D : X → Spectrum ι M) (Q : X → State Ω I) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (A : Budget ι G) (u : H), ‖u‖ = 1 ∧
      Procedure D A 1 0 (fun x => atom (vacuum (D x).Space) u) Q

theorem Physical.total (h : Physical G D Q) (x : X) : (Q x).total = 1 := by
  obtain ⟨H,hH,hI,hC,hF,A,u,hu,h⟩ := h
  rw [h.total le_rfl,atom_norm,vacuum_norm,hu,one_mul,one_pow]

theorem Physical.coin (h : Physical G D Q) (R : Test Ω I J) :
    Recorded G D (fun x => R.coin (Q x)) := by
  obtain ⟨H,hH,hI,hC,hF,A,u,hu,h⟩ := h
  exact collected_iff.mp ⟨H,hH,hI,hC,hF,A,u,hu,h.coin R⟩

theorem Physical.bound (h : Physical G D Q) (x y : X) :
    half (Q x) (Q y) ≤ operational G D x y := by
  refine half_le _ _ ((h.total x).trans (h.total y).symm) (operational_nonneg _ _ _ _) ?_
  intro J hJ R
  rw [← R.coin_real,← R.coin_real]
  exact (h.coin R).bound x y (measurableSet_singleton true)

theorem terminal (D : X → Spectrum ι M) (R : Receiver ι H G) (hi : ‖R.input‖ = 1) :
    Physical G D (fun x => release (Post.identity H) () (prepared (D x) R)) := by
  let A : Budget ι G := ⟨R.strength,R.nonneg,R.total⟩
  let S : Program ι H := ⟨R.field,R.strong,R.hermitian,R.small⟩
  have he (x : X) : prepared (D x) R =
      transit A (D x) S 0 1 (atom (vacuum (D x).Space) R.input) := by
    rw [transit,Boson.Tower.travel_full]
    exact tendsto_nhds_unique (strong_vacuum _ R)
      ((Boson.spectral (D x) (Boson.blank A S)).converges zero_le_one _)
  simp_rw [he]
  exact ⟨H,_,_,_,inferInstance,A,R.input,hi,.finish zero_le_one _ S _ _⟩

/-- `comparisons` is given by `insert 0 {d | ∃ (Ω I : Type) (_ : MeasurableSpace Ω) (_ : Fintype
I) (_ : DecidableEq I) (Q : X → State Ω I), Physical G D Q ∧ d = half (Q x) (Q y)}`. -/
def comparisons (G : ℝ) (D : X → Spectrum ι M) (x y : X) : Set ℝ :=
  insert 0 {d | ∃ (Ω I : Type) (_ : MeasurableSpace Ω) (_ : Fintype I) (_ : DecidableEq I)
    (Q : X → State Ω I), Physical G D Q ∧ d = half (Q x) (Q y)}

/-- `distance` is given by `sSup (comparisons G D x y)`. -/
def distance (G : ℝ) (D : X → Spectrum ι M) (x y : X) := sSup (comparisons G D x y)

theorem distance_exact (G : ℝ) (D : X → Spectrum ι M) (x y : X) :
    distance G D x y = Wick.During.distance G (D x) (D y) := by
  have hu : operational G D x y ∈ upperBounds (comparisons G D x y) := by
    rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,Q,hQ,rfl⟩)
    · exact operational_nonneg _ _ _ _
    exact hQ.bound x y
  refine le_antisymm ((csSup_le (Set.insert_nonempty _ _) hu).trans_eq ?_) ?_
  · rw [operational_exact,Boson.distance_exact]
  rw [Boson.distance_trace]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,hi,rfl⟩)
  · exact le_csSup ⟨_,hu⟩ (Set.mem_insert _ _)
  exact le_csSup ⟨_,hu⟩ (Or.inr ⟨Unit,Ix H,_,_,_,_,terminal D R hi,(release_half () _ _
    ((prepared_norm (D x) R).trans (prepared_norm (D y) R).symm)).symm⟩)


end Field
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
