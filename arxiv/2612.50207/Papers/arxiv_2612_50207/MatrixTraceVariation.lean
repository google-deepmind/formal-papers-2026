/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Tactic

/-! # Variation and integration for a positive matrix measure and its trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ContinuousLinearMap
open scoped Matrix.Norms.L2Operator ENNReal

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The operator norm of a positive semidefinite real matrix is at most its trace. -/
theorem matrixPosSemidef_opNorm_le_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  let h := hA.isHermitian
  calc
    ‖A‖ = ‖diagonal h.eigenvalues‖ := by
      conv_lhs => rw [h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ ≤ A.trace := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hA.trace_nonneg]
      intro i
      rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i), h.trace_eq_sum_eigenvalues]
      exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The trace measure dominates the operator-norm variation on every set. -/
theorem matrixTrace_variation_le (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ s, MeasurableSet s → (μ s).PosSemidef)
    (htrace : ∀ s, MeasurableSet s → (μ s).trace = ν.real s) : μ.variation ≤ ν := by
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro s hs
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top ν s)).mp
  simpa only [toReal_eNorm, ← measureReal_def, ← htrace s hs] using
    matrixPosSemidef_opNorm_le_trace (hpos s hs)

theorem scalar_integral_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (T : F →L[ℝ] ℝ) (μ : VectorMeasure ℝ F) (ν : Measure ℝ)
    (hdom : μ.variation ≤ ν) (htrace : ∀ s, MeasurableSet s → T (μ s) = ν.real s)
    {f : ℝ → ℝ} (hf : Integrable f ν) : T (∫ᵛ z, f z ∂•μ) = ∫ z, f z ∂ν := by
  let B : ℝ →L[ℝ] F →L[ℝ] ℝ := (compL ℝ F F ℝ T) ∘L (lsmul ℝ ℝ)
  have hμ := dominatedFinMeasAdditive_cbmApplyMeasure μ B
  have hν := hμ.of_measure_le hdom B.opNorm_nonneg
  have hcomm : T (∫ᵛ z, f z ∂•μ) = ∫ᵛ z, f z ∂[B; μ] := by
    apply (hf.mono_measure hdom).induction
      (P := fun v ↦ T (∫ᵛ z, v z ∂•μ) = ∫ᵛ z, v z ∂[B; μ])
    · intro a s hs hμs
      simp only [VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _ hs hμs.ne]
      rfl
    · intro v w _ hv hw hv' hw'
      simp only [Pi.add_apply, VectorMeasure.integral_fun_add hv hw, map_add, hv', hw']
    · exact isClosed_eq (T.continuous.comp VectorMeasure.continuous_integral)
        VectorMeasure.continuous_integral
    · intro v w hvw _ hv
      simpa only [← VectorMeasure.integral_congr_ae hvw] using hv
  change T (∫ᵛ z, f z ∂•μ) = _
  rw [hcomm]
  rw [VectorMeasure.integral_eq_setToFun, MeasureTheory.integral_eq_setToFun]
  calc
    _ = setToFun ν (μ.transpose B) hν f :=
      (setToFun_congr_measure_of_integrable 1 (by simp) (by simpa using hdom) hν hμ f hf).symm
    _ = _ := by
      apply setToFun_congr_left' _ _ (fun s hs _ ↦ ?_)
      apply ContinuousLinearMap.ext
      intro a
      rw [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply,
        weightedSMul_apply]
      change T (a • μ s) = ν.real s • a
      rw [map_smul, htrace s hs, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Integration against the trace measure commutes with the matrix trace for every
scalar function integrable with respect to the trace measure. -/
theorem matrixTrace_integral_eq (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ s, MeasurableSet s → (μ s).PosSemidef)
    (htrace : ∀ s, MeasurableSet s → (μ s).trace = ν.real s)
    {f : ℝ → ℝ} (hf : Integrable f ν) : (∫ᵛ z, f z ∂•μ).trace = ∫ z, f z ∂ν :=
  scalar_integral_apply (traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap μ ν
    (matrixTrace_variation_le μ ν hpos htrace) htrace hf

end Papers.arxiv_2612_50207
