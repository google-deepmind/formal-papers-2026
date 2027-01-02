/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurLocalLawCount
public import Papers.arxiv_2612_50207.RidgeHatSpectrumContinuity
import Mathlib.Tactic

/-! # Measurability of the empirical conditional resolvent trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

private theorem matrix_prod_measurable {Ω : Type*} [MeasurableSpace Ω] {r s t : ℕ}
    {A : Ω → Matrix (Fin r) (Fin s) ℝ} {B : Ω → Matrix (Fin s) (Fin t) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω * B ω) := by
  apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun l _ ↦
    (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp hB)))

/-- The signed Schur trace at a fixed imaginary width is measurable jointly in both
designs, also when its real evaluation level is chosen from the second view. -/
theorem signedSampleSchurNormalizedTrace_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n r p q : ℕ} (hn : 0<n) (x y : ℝ) (hy : 0<y)
    (X : Ω → Matrix (Fin r) (Fin p) ℝ) (Y : Ω → Matrix (Fin r) (Fin q) ℝ)
    (T : Ω → ℝ) (w : ℝ) (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) :
    Measurable (fun ω ↦ signedSampleSchurNormalizedTrace n (X ω) (Y ω) x y (T ω) w) := by
  let H := fun ω ↦ ridgeHatMatrix n (Y ω) y
  have hH : Measurable H := (ridgeHatMatrix_continuous_data hn y hy).measurable.comp hY
  let W := fun ω ↦ T ω • (1 : Matrix (Fin r) (Fin r) ℝ) - (T ω)⁻¹ • H ω
  have hW : Measurable W := by
    apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro j
    exact (hT.mul_const ((1 : Matrix (Fin r) (Fin r) ℝ) i j)).sub
      (hT.inv.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)))
  let Q := fun ω ↦ (X ω)ᵀ * W ω * X ω
  have hL := continuous_id.matrix_transpose.measurable.comp hX
  have hQ : Measurable Q := matrix_prod_measurable (matrix_prod_measurable hL hW) hX
  have hS : Measurable (fun ω ↦ signedSampleSchur n (X ω) (Y ω) x y (T ω)) := by
    apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro j
    exact ((hT.mul_const x).mul_const ((1 : Matrix (Fin p) (Fin p) ℝ) i j)).add
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hQ)).const_mul ((n:ℝ)⁻¹))
  have hR := (continuous_id.matrix_map Complex.continuous_ofReal).measurable.comp hS
  have hI : Measurable (fun A : Matrix (Fin p) (Fin p) ℂ ↦ A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  let Z := fun ω ↦ (signedSampleSchur n (X ω) (Y ω) x y (T ω)).map Complex.ofReal -
    ((w:ℂ)*Complex.I) • 1
  have hZ : Measurable Z := by
    apply Measurable.of_eval; intro i; apply Measurable.of_eval; intro j
    exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR)).sub_const _)
  exact (continuous_id.matrix_trace.measurable.comp (hI.comp hZ)).div_const _

end Papers.arxiv_2612_50207
