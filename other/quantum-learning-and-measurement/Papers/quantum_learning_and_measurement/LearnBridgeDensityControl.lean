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

public import Papers.quantum_learning_and_measurement.LearnBridgeDensitySpin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality of the continuous calibration metric with the half trace supremum
-/

open MeasureTheory Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Density
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower
open Probe (Op expect)
open Readout (sendL send_one send_adjoint effect reduced)
open Setting (send)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
open Feedback
open Joint (atom atom_norm)
open Readout (yes yes_born)
universe u
variable {a T : ℝ} (U V : Device.{u} a)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `outputs` is given by `insert 0 {x | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ :
InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H) (S : Bath H 1), x = half
(finalKet U T S) (finalKet V T S)}`. -/
def outputs (T : ℝ) (U V : Device.{u} a) : Set ℝ :=
  insert 0 {x | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H) (S : Bath H 1),
    x = half (finalKet U T S) (finalKet V T S)}

/-- `metric` is given by `sSup (outputs T U V)`. -/
def metric (T : ℝ) (U V : Device.{u} a) := sSup (outputs T U V)

theorem metric_trace (ha : 0 < a) (hT : 0 ≤ T) :
    Policy.metric T U V = metric T U V := by
  have hu : Policy.metric T U V ∈ upperBounds (outputs T U V) := by
    rintro _ (rfl | ⟨H,hH,hI,hC,hF,S,rfl⟩)
    · exact Policy.nonneg ha hT _ _ _
    exact half_le_metric U V ha hT S
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
    (csSup_le (Set.insert_nonempty _ _) hu)
  rintro _ (rfl | ⟨S,hS,rfl⟩)
  · exact le_csSup ⟨_,hu⟩ (Set.mem_insert _ _)
  have hf : FiniteDimensional ℂ S.H := hS
  have hc : CompleteSpace S.H := FiniteDimensional.completeSpace ℂ _
  exact (born_le_half U V ha hT S.setting).trans
    (le_csSup ⟨_,hu⟩ (Or.inr ⟨S.H,_,_,hc,hf,S.setting.system,rfl⟩))

theorem metric_feedback {X : Type*} (ha : 0 < a) (hT : 0 ≤ T)
    (M : X → Device.{u} a) (x y : X) :
    sSup (eventDifferences T M x y) = metric T (M x) (M y) :=
  (event_metric ha hT M x y).trans (metric_trace _ _ ha hT)

theorem continuous {X : Type*} [Nonempty X] (ha : 0 < a) (hT : 0 < T)
    (M : X → Device.{u} a) :
    EquivalentConditions ha hT M (metric T) (experiments T M) := by
  rw [show metric T = Policy.metric.{u} (a := a) T from
    funext fun U => funext fun V => (metric_trace U V ha hT.le).symm]
  exact Feedback.continuous ha hT M


end Density
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
