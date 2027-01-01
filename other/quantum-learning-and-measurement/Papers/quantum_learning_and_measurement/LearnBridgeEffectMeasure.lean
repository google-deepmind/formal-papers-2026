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

public import Papers.quantum_learning_and_measurement.LearnBridgeSendOperator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized event effects and the induced classical laws
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
namespace Readout
variable {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace H] [CompleteSpace G]

/-- Fields of `Detector` for normalized event effects and the induced classical laws: `branch`,
`empty`, `total`, `additive`. -/
structure Detector (Ω H G : Type*) [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] where
  /-- `Detector.branch` has type `Set Ω → H →L[ℂ] G`. -/
  branch : Set Ω → H →L[ℂ] G
  /-- `Detector.empty` has type `effect (branch ∅) = 0`. -/
  empty : effect (branch ∅) = 0
  /-- `Detector.total` has type `effect (branch Set.univ) = 1`. -/
  total : effect (branch Set.univ) = 1
  /-- `Detector.additive` in normalized event effects and the induced classical laws. -/
  additive : ∀ f : ℕ → Set Ω, (∀ i, MeasurableSet (f i)) →
    Pairwise (Function.onFun Disjoint f) →
      HasSum (fun i => effect (branch (f i))) (effect (branch (⋃ i, f i)))

/-- `state` is given by `Complex.reCLM.comp ((expect x).restrictScalars ℝ)`. -/
def state (x : H) : Op H →L[ℝ] ℝ := Complex.reCLM.comp ((expect x).restrictScalars ℝ)

/-- `reduced` is given by `(state v).comp (sendL.restrictScalars ℝ)`. -/
def reduced (v : Joint E H) : Op H →L[ℝ] ℝ :=
  (state v).comp (sendL.restrictScalars ℝ)

omit [CompleteSpace H] in
theorem state_one (x : H) : state x 1 = ‖x‖^2 := by
  change RCLike.re (inner ℂ x x) = _
  exact inner_self_eq_norm_sq _

omit [CompleteSpace H] in
theorem reduced_one (v : Joint E H) : reduced v 1 = ‖v‖^2 := by
  change RCLike.re (inner ℂ v (send (1:Op H) v)) = _
  rw [send_one,inner_self_eq_norm_sq]

theorem state_effect (x : H) (A : H →L[ℂ] G) : state x (effect A) = ‖A x‖^2 := by
  change RCLike.re (inner ℂ x (A.adjoint (A x))) = _
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq]

theorem reduced_effect (v : Joint E H) (A : H →L[ℂ] G) :
    reduced v (effect A) = ‖send A v‖^2 := by
  change RCLike.re (inner ℂ v (send (effect A) v)) = _
  rw [send_effect,ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq]

namespace Detector

variable (D : Detector Ω H G) (L : Op H →L[ℝ] ℝ)
  (hL : ∀ A : H →L[ℂ] G, 0 ≤ L (effect A))

/-- `law` in normalized event effects and the induced classical laws. -/
def law (hL : ∀ A : H →L[ℂ] G, 0 ≤ L (effect A)) : Measure Ω :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (L (effect (D.branch s))))
    (by rw [D.empty,map_zero,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := (D.additive f hm hd).mapL L
      rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => hL _) h.summable])

theorem law_apply {s : Set Ω} (hs : MeasurableSet s) :
    D.law L hL s = ENNReal.ofReal (L (effect (D.branch s))) :=
  Measure.ofMeasurable_apply _ hs

theorem law_univ : D.law L hL Set.univ = ENNReal.ofReal (L 1) := by
  rw [law_apply _ _ _ MeasurableSet.univ,D.total]

end Detector


end Readout
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
