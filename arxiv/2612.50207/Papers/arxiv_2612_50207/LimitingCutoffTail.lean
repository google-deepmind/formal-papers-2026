/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedEdgeCutoffKernel
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic

/-! # Removing the cutoff in the limiting matrix integral -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The variation bound transfers scalar boundary integrability to the matrix integral.
Removing the cutoff costs at most the scalar boundary integral over the last interval. -/
theorem limitingInverse_integrable_and_cutoff_tail
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν] (hdom : μ.variation ≤ ν)
    {e t₀ R B τ : ℝ} (hsupp : ∀ᵐ z ∂ν, z ≤ e) (hatom : ν {e} = 0)
    (hI : IntegrableOn (fun z : ℝ ↦ (e-z)⁻¹) (Iic e) ν)
    (hnear : ∀ r : ℝ, 0 < r → r ≤ R → (∫ z in Icc (e-r) e, (e-z)⁻¹ ∂ν) ≤ B*Real.sqrt r)
    (he : e ≤ t₀) (hτ : 0 < τ) (hτR : 2*τ ≤ R) :
    μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧
      ‖(∫ᵛ z, (t₀-z)⁻¹ ∂•μ) - (∫ᵛ z, fixedEdgeCutoff e τ z * (t₀-z)⁻¹ ∂•μ)‖ ≤
        B*Real.sqrt (2*τ) := by
  let g := fun z : ℝ ↦ (e-z)⁻¹
  let f := fun z : ℝ ↦ (t₀-z)⁻¹
  let χ := fixedEdgeCutoff e τ
  let cut := fun z ↦ χ z * f z
  let D := Icc (e-2*τ) e
  have hg : Integrable g ν := by
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂ν, z ∈ Iic e from hsupp)] using hI
  have hne : ∀ᵐ z ∂ν, z ≠ e := by simpa [ae_iff] using hatom
  have hlt : ∀ᵐ z ∂ν, z < e := by
    filter_upwards [hsupp, hne] with z hz hne'
    exact lt_of_le_of_ne hz hne'
  have domination (z : ℝ) (hz : z < e) : 0 ≤ f z ∧ f z ≤ g z := by
    exact ⟨inv_nonneg.mpr (sub_nonneg.mpr (hz.le.trans he)),
      inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_right he z)⟩
  have hf : Integrable f ν := by
    apply hg.mono' (by dsimp [f]; fun_prop)
    filter_upwards [hlt] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (domination z hz).1] using (domination z hz).2
  have hc := fixedEdgeCutoff_spec e hτ
  let ψ := cutoffInverseTest χ t₀ hτ
  have hcut : Integrable cut ν := by
    have hψ : ⇑ψ = cut := funext (cutoffInverseTest_apply χ hτ he hc.2.2)
    rw [← hψ]
    exact ψ.integrable ν
  have hfμ : μ.Integrable f := hf.mono_measure hdom
  have hcutμ : μ.Integrable cut := hcut.mono_measure hdom
  refine ⟨hfμ, ?_⟩
  change ‖(∫ᵛ z, f z ∂•μ) - (∫ᵛ z, cut z ∂•μ)‖ ≤ _
  rw [← VectorMeasure.integral_fun_sub hfμ hcutμ]
  have htail : ∀ᵐ z ∂ν, ‖f z-cut z‖ ≤ D.indicator g z := by
    filter_upwards [hlt] with z hz
    by_cases hx : z ∈ D
    · rw [indicator_of_mem hx]
      have hd := domination z hz
      have hcf : cut z ≤ f z := mul_le_of_le_one_left hd.1 (hc.1 z).2
      have hcf₀ : 0 ≤ cut z := mul_nonneg (hc.1 z).1 hd.1
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hcf)]
      exact (sub_le_self _ hcf₀).trans hd.2
    · have hleft : z ≤ e-2*τ := by
        by_contra! h
        exact hx ⟨h.le, hz.le⟩
      have hone : χ z = 1 := hc.2.1 z hleft
      simp only [indicator_of_notMem hx, cut, hone, one_mul, sub_self, norm_zero, le_refl]
  calc ‖∫ᵛ z, f z-cut z ∂•μ‖ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Two →L[ℝ] Two)‖ *
           ∫ z, ‖f z-cut z‖ ∂μ.variation := VectorMeasure.norm_integral_le_integral_norm
       _ ≤ ∫ z, ‖f z-cut z‖ ∂μ.variation := mul_le_of_le_one_left
         (integral_nonneg fun _ ↦ norm_nonneg _) ContinuousLinearMap.opNorm_lsmul_le
       _ ≤ ∫ z, ‖f z-cut z‖ ∂ν :=
         integral_mono_measure hdom (.of_forall fun _ ↦ norm_nonneg _) (hf.sub hcut).norm
       _ ≤ ∫ z, D.indicator g z ∂ν :=
         integral_mono_ae (hf.sub hcut).norm (hg.indicator measurableSet_Icc) htail
       _ = ∫ z in D, g z ∂ν := integral_indicator measurableSet_Icc
       _ ≤ _ := hnear (2*τ) (by positivity) hτR

end Papers.arxiv_2612_50207
