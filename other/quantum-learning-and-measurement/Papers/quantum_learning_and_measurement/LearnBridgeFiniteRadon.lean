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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackCalibration
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite-dimensional vector density from the scalar Radon–Nikodym theorem
-/

open Finset MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Feedback

variable {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ν : Measure Y} [SigmaFinite ν] {s : Set Y}

theorem finite_radon (Q : VectorMeasure Y V)
    (h : ∀ s, MeasurableSet s → ν s = 0 → Q s = 0) :
    ∃ D : Y → V, Integrable D ν ∧ ∀ s, MeasurableSet s → (∫ y in s, D y ∂ν) = Q s := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let B := Module.finBasis ℝ V
  let σ : Fin (Module.finrank ℝ V) → SignedMeasure Y :=
    fun i => Q.mapRange (B.coord i).toAddMonoidHom (B.coord i).continuous_of_finiteDimensional
  have hc (i) : σ i ≪ᵥ ν.toENNRealVectorMeasure := by
    intro s hs
    by_cases hm : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply,ite_eq_left hm] at hs
      change B.coord i (Q s) = 0
      rw [h s hm hs,map_zero]
    exact (σ i).not_measurable' hm
  let F (i : Fin (Module.finrank ℝ V)) (y : Y) := (σ i).rnDeriv ν y • B i
  have hf (i) : Integrable (F i) ν := ((σ i).integrable_rnDeriv ν).smul_const _
  refine ⟨fun y => ∑ i, F i y,integrable_finsetSum _ (fun i _ => hf i),?_⟩
  intro s hs
  rw [integral_finsetSum _ (fun i _ => (hf i).integrableOn)]
  refine Eq.trans ?_ (B.sum_repr (Q s))
  refine sum_congr rfl fun i _ => ?_
  unfold F
  rw [integral_smul_const,← withDensityᵥ_apply ((σ i).integrable_rnDeriv ν) hs,
    (σ i).withDensityᵥ_rnDeriv_eq ν (hc i)]
  rfl


end QuantumLearning.Control.Feedback
end

end Papers.quantum_learning_and_measurement
