/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LimitingBoundaryIntegral
public import Papers.arxiv_2612_50207.MatrixTraceVariation
import Mathlib.Tactic

/-! # The right limit of the negative matrix resolvent integral -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- A single integrable kernel dominates all exterior levels. Thus the negative matrix
integral is continuous from the right down to the edge, in operator norm. -/
theorem neg_weightedInverseIntegral_tendsto_from_right (μ : VectorMeasure ℝ Two) (ν : Measure ℝ)
    (hdom : μ.variation ≤ ν) {e s : ℝ} (hsupp : ∀ᵐ z ∂ν, z ≤ e) (hatom : ν {e} = 0)
    (hI : IntegrableOn (fun z : ℝ ↦ (e-z)⁻¹) (Iic e) ν) (hs : e ≤ s) :
    Tendsto (fun t : ℝ ↦ -(∫ᵛ z, (t-z)⁻¹ ∂•μ)) (𝓝[>] s)
      (𝓝 (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))) := by
  have hIν : Integrable (fun z : ℝ ↦ (e-z)⁻¹) ν := by
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂ν, z ∈ Iic e from hsupp)] using hI
  have hne : ∀ᵐ z ∂ν, z ≠ e := by simpa [ae_iff] using hatom
  have hlt : ∀ᵐ z ∂μ.variation, z < e := by
    apply ae_mono hdom
    filter_upwards [hsupp, hne] with z h₁ h₂ using lt_of_le_of_ne h₁ h₂
  apply Filter.Tendsto.neg
  apply VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun z : ℝ ↦ (e-z)⁻¹)
  · exact .of_forall fun t ↦ by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hlt] with z hz
    have hte : e ≤ t := hs.trans (le_of_lt ht)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hz.le.trans hte)))]
    exact inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_right hte z)
  · exact hIν.mono_measure hdom
  · filter_upwards [hlt] with z hz
    apply Filter.Tendsto.inv₀ _ (sub_ne_zero.mpr (hz.trans_le hs).ne')
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const z)

/-- For a positive matrix measure, the local trace mass bound supplies the boundary
integrability and the domination needed to take the exterior limit. -/
theorem neg_weightedInverseIntegral_boundary_of_edgeMass (μ : VectorMeasure ℝ Two)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hpos : ∀ s, MeasurableSet s → (μ s).PosSemidef)
    (htrace : ∀ s, MeasurableSet s → (μ s).trace = ν.real s)
    {e R K : ℝ} (hsupp : ∀ᵐ z ∂ν, z ≤ e) (hR : 0 < R)
    (hm : ∀ r : ℝ, 0 < r → r ≤ R → ν.real (Icc (e-r) e) ≤ K*(r*Real.sqrt r)) :
    μ.Integrable (fun z : ℝ ↦ (e-z)⁻¹) ∧
      Tendsto (fun t : ℝ ↦ -(∫ᵛ z, (t-z)⁻¹ ∂•μ)) (𝓝[>] e)
        (𝓝 (-(∫ᵛ z, (e-z)⁻¹ ∂•μ))) := by
  have hdom := matrixTrace_variation_le μ ν hpos htrace
  exact ⟨(boundaryEdge_integrable_of_ae_le ν hsupp hR hm).mono_measure hdom,
    neg_weightedInverseIntegral_tendsto_from_right μ ν hdom hsupp
      (boundaryEdge_mass_singleton_eq_zero ν hR hm) (boundaryEdge_integrableOn_Iic ν hR hm) le_rfl⟩

end Papers.arxiv_2612_50207
