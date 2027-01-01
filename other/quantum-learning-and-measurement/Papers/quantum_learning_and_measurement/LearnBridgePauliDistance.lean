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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliProcedure
public import Papers.quantum_learning_and_measurement.LearnBridgeCqTriangle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Half trace distance under qubit coupling and feedback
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

/-- `gaps` is given by `insert 0 {e | ∃ (Ω I : Type) (_ : MeasurableSpace Ω) (_ : Fintype I) (_ :
DecidableEq I) (P : Z → Cq.State Ω I), Physical T M P ∧ e = Cq.half (P x) (P y)}`. -/
def gaps (T : ℝ) (M : Z → Device.{u} a) (x y : Z) : Set ℝ :=
  insert 0 {e | ∃ (Ω I : Type) (_ : MeasurableSpace Ω) (_ : Fintype I) (_ : DecidableEq I)
    (P : Z → Cq.State Ω I), Physical T M P ∧ e = Cq.half (P x) (P y)}

/-- `distance` is given by `sSup (gaps T M x y)`. -/
def distance (T : ℝ) (M : Z → Device.{u} a) (x y : Z) := sSup (gaps T M x y)

theorem bounded (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    Policy.metric T (M x) (M y) ∈ upperBounds (gaps T M x y) := by
  rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,P,h,rfl⟩)
  · exact Policy.nonneg ha hT _ _ _
  exact h.enlarge.bound ha hT x y

theorem nonnegative (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    0 ≤ distance T M x y :=
  le_csSup ⟨_,bounded x y ha hT M⟩ (Set.mem_insert _ _)

theorem Physical.le (h : Physical T M P) (ha : 0 < a) (hT : 0 ≤ T) :
    Cq.half (P x) (P y) ≤ distance T M x y :=
  le_csSup ⟨_,bounded x y ha hT M⟩ (Or.inr ⟨Ω,I,_,_,_,P,h,rfl⟩)

theorem upper (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    distance T M x y ≤ Policy.metric T (M x) (M y) :=
  csSup_le (Set.insert_nonempty _ _) (bounded x y ha hT M)

theorem reverse (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    distance T M x y ≤ distance T M y x := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,P,h,rfl⟩)
  · exact nonnegative y x ha hT M
  rw [Cq.half_symm _ _ ((h.enlarge.total x).trans (h.enlarge.total y).symm)]
  exact h.le y x ha hT

theorem triangle (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    distance T M x z ≤ distance T M x y + distance T M y z := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,P,h,rfl⟩)
  · exact add_nonneg (nonnegative x y ha hT M) (nonnegative y z ha hT M)
  exact (Cq.half_triangle (P x) (P y) (P z)
    ((h.enlarge.total x).trans (h.enlarge.total y).symm)
    ((h.enlarge.total y).trans (h.enlarge.total z).symm)).trans
      (add_le_add (h.le x y ha hT) (h.le y z ha hT))


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
