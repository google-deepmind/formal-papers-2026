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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliEncoding

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact event form of operational distance for the three Pauli axes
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

/-- `events` is given by `insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Z → Measure Ω)
(s : Set Ω), Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}`. -/
def events (T : ℝ) (M : Z → Device.{u} a) (x y : Z) : Set ℝ :=
  insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Z → Measure Ω) (s : Set Ω),
    Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}

theorem event_exact (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    sSup (events T M x y) = distance T M x y := by
  have hu : distance T M x y ∈ upperBounds (events T M x y) := by
    rintro _ (rfl | ⟨Ω,hΩ,μ,s,h,hs,rfl⟩)
    · exact nonnegative x y ha hT M
    exact h.bound x y hs ha hT
  have h0 := le_csSup ⟨_,hu⟩ (Set.mem_insert 0 _)
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) hu)
    (csSup_le (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,P,h,rfl⟩)
  · exact h0
  refine Cq.half_le _ _ ((h.enlarge.total x).trans (h.enlarge.total y).symm)
    h0 fun J hJ D => ?_
  rw [← D.coin_real,← D.coin_real]
  exact le_csSup ⟨_,hu⟩ (Or.inr ⟨Bool,_,_,{true},h.coin D,measurableSet_singleton true,rfl⟩)


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
