/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BoundaryEdgeIntegral
import Mathlib.Tactic

/-! # Integrability of the limiting boundary kernel in Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Set

/-- On the support below the edge, the kernel is bounded away from the final interval.
Together with the local mass estimate this proves integrability on the whole half-line. -/
theorem boundaryEdge_integrableOn_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] {e R K : ℝ}
    (hR : 0 < R)
    (hm : ∀ r : ℝ, 0 < r → r ≤ R → μ.real (Icc (e-r) e) ≤ K*(r*Real.sqrt r)) :
    IntegrableOn (fun x : ℝ ↦ (e-x)⁻¹) (Iic e) μ := by
  have hfar : IntegrableOn (fun x : ℝ ↦ (e-x)⁻¹) (Iic (e-R)) μ := by
    apply Measure.integrableOn_of_bounded (measure_ne_top _ _) (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iic] with x hx
    have hxR : R ≤ e-x := by linarith only [show x ≤ e-R from hx]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hR.le.trans hxR))] using
      inv_anti₀ hR hxR
  obtain ⟨hnear, _⟩ := boundaryEdge_integrableOn_and_integral_le μ hm hR le_rfl
  apply (hfar.union hnear).mono_set
  intro x hx
  exact (le_total x (e-R)).imp_right fun hlo ↦ ⟨hlo, hx⟩

/-- For a limit measure supported below the edge, the boundary kernel is integrable
against the full measure. -/
theorem boundaryEdge_integrable_of_ae_le (μ : Measure ℝ) [IsFiniteMeasure μ] {e R K : ℝ}
    (hsupp : ∀ᵐ x ∂μ, x ≤ e) (hR : 0 < R)
    (hm : ∀ r : ℝ, 0 < r → r ≤ R → μ.real (Icc (e-r) e) ≤ K*(r*Real.sqrt r)) :
    Integrable (fun x : ℝ ↦ (e-x)⁻¹) μ := by
  have hi := boundaryEdge_integrableOn_Iic μ hR hm
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ x ∂μ, x ∈ Iic e from hsupp)] using hi

end Papers.arxiv_2612_50207
