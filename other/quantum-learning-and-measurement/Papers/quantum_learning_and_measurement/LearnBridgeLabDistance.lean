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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabProcedure
public import Papers.quantum_learning_and_measurement.LearnBridgeCqDefinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operational half trace distance under the finite per-policy bounds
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

open Control.Cq (half release_half)
open Control.Density (Ix)
open Wick.During (operational operational_nonneg)
open Boson (operational_exact strong_vacuum prepared_norm)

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
  exact ⟨H,_,_,_,inferInstance,A,Module.finrank ℂ H,0,R.input,hi,by simp [Ix],
    .finish le_rfl zero_le_one _ S _ _⟩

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
    exact hQ.enlarge.bound x y
  refine le_antisymm ((csSup_le (Set.insert_nonempty _ _) hu).trans_eq ?_) ?_
  · rw [operational_exact,Boson.distance_exact]
  rw [Boson.distance_trace]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,hi,rfl⟩)
  · exact le_csSup ⟨_,hu⟩ (Set.mem_insert _ _)
  exact le_csSup ⟨_,hu⟩ (Or.inr ⟨Unit,Ix H,_,_,_,_,terminal D R hi,(release_half () _ _
    ((prepared_norm (D x) R).trans (prepared_norm (D y) R).symm)).symm⟩)


theorem Physical.invariant (h : Physical G D Q) {x y : X} (he : distance G D x y = 0) :
    Q x = Q y := by
  have ht := (h.enlarge.total x).trans (h.enlarge.total y).symm
  apply (Control.Cq.half_zero_iff _ _ ht).mp
  apply le_antisymm _ (Control.Cq.nonneg _ _ ht)
  rw [distance_exact, Boson.distance_exact] at he
  exact (h.enlarge.bound x y).trans_eq ((operational_exact D G x y).trans he)


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
