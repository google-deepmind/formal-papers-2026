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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqBounded
public import Papers.quantum_learning_and_measurement.LearnBridgeDensityControl

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The bounded exposure pseudometric including any final classical and quantum records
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

open Feedback (Instrument outgoing outgoing_norm)
open Joint (atom atom_norm)
universe u
variable {X : Type*} {a T l b r : ℝ}
    {M : X → Device.{u} a}
    {v : ∀ x, Joint (M x).E H}
    {Q : X → State Ω I}

/-- `Physical` is given by `∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_
: CompleteSpace H) (_ : FiniteDimensional ℂ H) (u : H), ‖u‖ = 1 ∧ Procedure M T 0 (fun x => atom
(M x).bath.e u) Q`. -/
def Physical (T : ℝ) (M : X → Device.{u} a) (Q : X → State Ω I) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (u : H), ‖u‖ = 1 ∧ Procedure M T 0 (fun x => atom (M x).bath.e u) Q

theorem Physical.total (h : Physical T M Q) (x : X) : (Q x).total = 1 := by
  obtain ⟨H,hH,hI,hC,hF,u,hu,h⟩ := h
  rw [h.total,atom_norm,Bath.unit,hu,one_mul,one_pow]

theorem Physical.coin (h : Physical T M Q) (D : Test Ω I J) :
    Feedback.Observed T M (fun x => D.coin (Q x)) := by
  obtain ⟨H,hH,hI,hC,hF,u,hu,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,u,hu,h.coin D⟩

theorem Physical.bound (h : Physical T M Q) (ha : 0 < a) (hT : 0 ≤ T) (x y : X) :
    half (Q x) (Q y) ≤ Policy.metric T (M x) (M y) := by
  refine half_le _ _ ((h.total x).trans (h.total y).symm) (Policy.nonneg ha hT _ _ _) ?_
  intro J hJ D
  obtain ⟨S,hS,hs⟩ := (h.coin D).finite (fun b : Bool => if b then x else y)
    ha.le hT (measurableSet_singleton true)
  have hx : (D.coin (Q x)).real {true} = S.read T (M x).bath := hs true
  have hy : (D.coin (Q y)).real {true} = S.read T (M y).bath := hs false
  rw [← D.coin_real,← D.coin_real,hx,hy]
  exact Policy.read_le ha hT hS _ _

/-- `comparisons` is given by `insert 0 {d | ∃ (Ω I : Type) (_ : MeasurableSpace Ω) (_ : Fintype
I) (_ : DecidableEq I) (Q : X → State Ω I), Physical T M Q ∧ d = half (Q x) (Q y)}`. -/
def comparisons (T : ℝ) (M : X → Device.{u} a) (x y : X) : Set ℝ :=
  insert 0 {d | ∃ (Ω I : Type) (_ : MeasurableSpace Ω) (_ : Fintype I) (_ : DecidableEq I)
    (Q : X → State Ω I), Physical T M Q ∧ d = half (Q x) (Q y)}

/-- `distance` is given by `sSup (comparisons T M x y)`. -/
def distance (T : ℝ) (M : X → Device.{u} a) (x y : X) := sSup (comparisons T M x y)

theorem distance_exact (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    distance T M x y = Policy.metric T (M x) (M y) := by
  have hu : Policy.metric T (M x) (M y) ∈ upperBounds (comparisons T M x y) := by
    rintro _ (rfl | ⟨Ω,I,hΩ,hI,hD,Q,hQ,rfl⟩)
    · exact Policy.nonneg ha hT _ _ _
    exact hQ.bound ha hT x y
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) hu) ?_
  rw [Density.metric_trace _ _ ha hT]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,S,rfl⟩)
  · exact le_csSup ⟨_,hu⟩ (Set.mem_insert _ _)
  let Q (x : X) := release (Post.identity H) () (Density.finalKet (M x) T S)
  have hQ : Physical T M Q :=
    ⟨H,hH,hI,hC,hF,S.e,S.unit,.finish hT _ S (Post.identity H) ()⟩
  exact le_csSup ⟨_,hu⟩ (Or.inr ⟨Unit,Ix H,_,_,_,Q,hQ,(release_half () _ _
    ((Density.final_norm (M x) hT S).trans (Density.final_norm (M y) hT S).symm)).symm⟩)

theorem continuous [Nonempty X] (ha : 0 < a) (hT : 0 < T) (M : X → Device.{u} a) :
    EquivalentConditions ha hT M (distance T id) (Feedback.experiments T M) := by
  rw [show distance T id = Policy.metric.{u} (a := a) T from
    funext fun U => funext fun V => distance_exact ha hT.le id U V]
  exact Feedback.continuous ha hT M


end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
