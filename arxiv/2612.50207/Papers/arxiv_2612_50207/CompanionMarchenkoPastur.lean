/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-! # The companion Marchenko–Pastur measure of a sample Gram matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set
open scoped ENNReal NNReal

/-- The companion Marchenko–Pastur measure for the n × n Gram matrix YYᵀ/n
when the number of columns divided by n tends to γ. The atom at zero has mass
max(1−γ,0). The continuous part has Lebesgue density on the open interval (a,b). -/
noncomputable def companionMarchenkoPastur (γ : ℝ) : Measure ℝ :=
  let a := (1-Real.sqrt γ)^2
  let b := (1+Real.sqrt γ)^2
  (1-γ).toNNReal • Measure.dirac 0 +
    (volume.restrict (Ioo a b)).withDensity
      (fun s ↦ ENNReal.ofReal (Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)))

private theorem companionMP_density_finite {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsFiniteMeasure ((volume.restrict (Ioo a b)).withDensity
      (fun s ↦ ENNReal.ofReal (Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)))) := by
  let C := Real.sqrt b/(2*Real.pi)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpow : IntegrableOn (fun s : ℝ ↦ s^(-(1/2:ℝ))) (Ioo 0 b) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mpr (by norm_num)
  have hI : Integrable (fun s : ℝ ↦ C*s^(-(1/2:ℝ))) (volume.restrict (Ioo a b)) :=
    (hpow.mono_set (Set.Ioo_subset_Ioo_left ha)).const_mul C
  have hS : ∀ᵐ s ∂volume.restrict (Ioo a b), s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun s : ℝ ↦ C*s^(-(1/2:ℝ))) :=
    hS.mono fun s hs ↦ mul_nonneg hC (Real.rpow_nonneg (ha.trans hs.1.le) _)
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal (∫ s in Ioo a b, C*s^(-(1/2:ℝ))) ≠ ⊤)
  rw [ofReal_integral_eq_lintegral_ofReal hI hnn]
  apply lintegral_mono_ae
  filter_upwards [hS] with s hs
  apply ENNReal.ofReal_le_ofReal
  have hs₀ : 0 < s := ha.trans_lt hs.1
  have hbd : Real.sqrt ((b-s)*(s-a)) ≤ Real.sqrt b * Real.sqrt s := by
    rw [Real.sqrt_mul (sub_nonneg.mpr hs.2.le)]
    exact mul_le_mul (Real.sqrt_le_sqrt (sub_le_self _ hs₀.le))
      (Real.sqrt_le_sqrt (sub_le_self _ ha)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s) ≤
        Real.sqrt b * Real.sqrt s/(2*Real.pi*s) :=
      div_le_div_of_nonneg_right hbd (by positivity)
    _ = C*s^(-(1/2:ℝ)) := by
      rw [Real.rpow_neg hs₀.le,← Real.sqrt_eq_rpow,← Real.sqrt_div_self]
      dsimp [C]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- The inverse square-root singularity at zero when γ=1 is integrable. -/
instance companionMarchenkoPastur_isFiniteMeasure (γ : ℝ) :
    IsFiniteMeasure (companionMarchenkoPastur γ) := by
  let _ := companionMP_density_finite (sq_nonneg (1-Real.sqrt γ))
    (sq_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg γ)))
  unfold companionMarchenkoPastur
  infer_instance

/-- The companion spectrum is almost surely between zero and the upper endpoint. -/
theorem companionMarchenkoPastur_ae_mem (γ : ℝ) (hγ : 0 < γ) :
    ∀ᵐ s ∂(companionMarchenkoPastur γ), s ∈ Icc 0 ((1+Real.sqrt γ)^2) := by
  let a := (1-Real.sqrt γ)^2
  let b := (1+Real.sqrt γ)^2
  have hb : 0 ≤ b := (sq_pos_of_pos (add_pos one_pos (Real.sqrt_pos.mpr hγ))).le
  have hDirac : ∀ᵐ s ∂(Measure.dirac (0:ℝ)), s ∈ Icc 0 b :=
    (MeasureTheory.ae_dirac_iff measurableSet_Icc).mpr ⟨le_rfl,hb⟩
  apply ae_add_measure_iff.mpr
  refine ⟨Measure.ae_smul_measure hDirac _,?_⟩
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))).mono
    fun s hs ↦ ⟨(sq_nonneg _).trans hs.1.le,hs.2.le⟩

/-- The continuous part contributes no mass at zero, including when γ=1. -/
theorem companionMarchenkoPastur_singleton_zero (γ : ℝ) :
    companionMarchenkoPastur γ {0} = ENNReal.ofReal (1-γ) := by
  simp [companionMarchenkoPastur,ENNReal.ofReal]

end Papers.arxiv_2612_50207
