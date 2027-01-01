module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SymmetricCampbell
public import Papers.arxiv_2611_05981.SoftFieldCentral

/-!
# First absolute moment and potential bounds in a bounded field window
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ : Measure ℝ} {T : ℝ}

theorem window_admissible [IsFiniteMeasure μ] (hs : mirror μ = μ)
    (hw : ∀ᵐ z ∂μ, |z| ≤ T) : Admissible μ := by
  refine ⟨hs, (integrable_const (exp T)).mono'
    continuous_cosh.measurable.aestronglyMeasurable ?_⟩
  filter_upwards [hw] with z hz
  rw [norm_of_nonneg (cosh_pos _).le, cosh_eq]
  have hp := exp_le_exp.mpr ((le_abs_self z).trans hz)
  have hn := exp_le_exp.mpr ((neg_le_abs z).trans hz)
  linarith

theorem Admissible.first_int (hm : Admissible μ) : Integrable (fun z ↦ |z|) μ := by
  refine hm.integrable continuous_id.abs.measurable (fun _ ↦ abs_nonneg _) fun z ↦ ?_
  rw [abs_le]
  constructor <;> linarith only [exp_pos z, exp_pos (-z), add_one_le_exp z, add_one_le_exp (-z)]

theorem Admissible.jump_first (hm : Admissible μ) :
    2 * (∫ z, w z * a z ∂μ) ≤ ∫ z, |z| + 2 ∂μ := by
  have := hm.finite
  have hi : Integrable (fun z ↦ w z * a z) μ :=
    (intensity_integrable _ measurable_id).mp
      (first_finite (intensity_nonneg μ) hm.pos_jump.1)
  have hg : Measurable (fun z ↦ w z * a z) :=
    (w_cont.mul a_cont).measurable
  have hn : Integrable (fun z ↦ w (-z) * a (-z)) μ :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_neg.aemeasurable).mp
      (show Integrable (fun z ↦ w z * a z) (mirror μ) by rw [hm.symm]; exact hi)
  have he := mirror_integral μ hg
  rw [hm.symm] at he
  have hl := integral_mono (hi.add hn) (hm.first_int.add (integrable_const (2 : ℝ))) jump_pair
  simp only [Pi.add_apply, integral_add hi hn, ← he, ← two_mul] at hl
  exact hl

theorem Admissible.first_window (hm : Admissible μ) (hw : ∀ᵐ z ∂μ, |z| ≤ T) :
    2 * (∫ x, x ∂compound (intensity μ)) ≤ (T + 2) * mass μ := by
  have := hm.finite
  rw [hm.cloud_first]
  refine hm.jump_first.trans ?_
  rw [mass_eq, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (hm.first_int.add (integrable_const _)) (integrable_const _) ?_
  filter_upwards [hw] with z hz
  exact add_le_add hz le_rfl

theorem Admissible.lower (hm : Admissible μ) : 4 / 5 * mass μ ≤ h μ := by
  have := hm.finite
  rw [mass, ← integral_const_mul, h]
  refine integral_mono (integrable_const _) (ratio_integrable _) fun z ↦ ?_
  rw [mul_one]
  exact four_fifths_le.trans (ratio_bounds z).1

theorem difference_map (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ν ∗ mirror ν = (ν.prod ν).map (fun x ↦ x.1 - x.2) := by
  have he := Measure.map_prod_map ν ν measurable_id measurable_neg
  rw [Measure.map_id] at he
  rw [Measure.conv, mirror, he, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem difference_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hp : ∀ᵐ x ∂ν, 0 ≤ x) (hi : Integrable (fun x ↦ x) ν) :
    (∫ z, |z| ∂ν ∗ mirror ν) ≤ 2 * ∫ x, x ∂ν := by
  rw [difference_map, integral_map (by fun_prop)
    (show Measurable (fun z : ℝ ↦ |z|) from continuous_id.abs.measurable).aestronglyMeasurable]
  have ha := hi.comp_fst ν
  have hb := hi.comp_snd ν
  have he : (∫ x, x.1 + x.2 ∂ν.prod ν) = 2 * ∫ x, x ∂ν := by
    rw [integral_add ha hb, integral_fun_fst (fun x : ℝ ↦ x), integral_fun_snd (fun x : ℝ ↦ x)]
    simp [two_mul]
  rw [← he]
  refine integral_mono_ae (ha.sub hb).abs (ha.add hb) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hp] with x h₁ h₂
  simpa only [abs_of_nonneg h₁, abs_of_nonneg h₂] using abs_sub x.1 x.2

theorem Admissible.absolute_moment (hm : Admissible μ) :
    (∫ z, |z| ∂kernel μ) ≤ 2 * ∫ z, w z * a z ∂μ := by
  have := hm.finite_intensity
  rw [← hm.cloud_first]
  exact difference_bound _ (compound_nonneg _) hm.compound_finite

end

end

end Papers.arxiv_2611_05981.Symmetric
