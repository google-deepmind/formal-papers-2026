/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Sections.Chord

/-!
# Cumulative lengths and area

Section coordinates are (vertical, horizontal), so the paper's width is
`Arithmetic.ht` and its vertical faces are the two end sections. For a finite
slope measure μ, a cut at u separates two independent slopes with product
measure 2 μ(−∞,u] μ(u,∞). Integrating first over cuts recovers the absolute
slope difference, including at atoms.
-/

@[expose] public section

namespace Papers.HeineShephard.Sections

open Arithmetic MeasureTheory Filter Set
open scoped ENNReal

private noncomputable def cut (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  (Ico z.1 z.2).indicator 1 u + (Ico z.2 z.1).indicator 1 u

private theorem measurable_cut : Measurable (Function.uncurry cut) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {a | a.1.1 ≤ a.2 ∧ a.2 < a.1.2}
  let T : Set ((ℝ × ℝ) × ℝ) := {a | a.1.2 ≤ a.2 ∧ a.2 < a.1.1}
  have hs : MeasurableSet S :=
    (measurableSet_le measurable_fst.fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
  have ht : MeasurableSet T :=
    (measurableSet_le measurable_fst.snd measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  exact (measurable_const.indicator hs).add (measurable_const.indicator ht)

private theorem integrable_interval (a b : ℝ) :
    Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)

private theorem cut_length (z : ℝ × ℝ) : (∫ u, cut z u) = |z.1 - z.2| := by
  unfold cut
  rw [integral_add (integrable_interval _ _) (integrable_interval _ _),
    integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico, Real.volume_real_Ico]
  rcases le_total z.1 z.2 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), zero_add]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem cut_integrable (hμ : Integrable (fun x => x) μ) :
    Integrable (Function.uncurry cut) ((μ.prod μ).prod volume) := by
  apply (integrable_prod_iff measurable_cut.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun z => (integrable_interval z.1 z.2).add
    (integrable_interval z.2 z.1), ?_⟩
  apply ((hμ.comp_fst μ).sub (hμ.comp_snd μ)).abs.congr
  refine Eventually.of_forall fun z => ?_
  change |z.1 - z.2| = ∫ u, ‖cut z u‖
  rw [← cut_length]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have h : 0 ≤ cut z u := by
    unfold cut
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  exact (Real.norm_of_nonneg h).symm

private theorem cut_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    (∫ z, cut z u ∂μ.prod μ) = 2 * (μ.real (Iic u) * (μ.real univ - μ.real (Iic u))) := by
  have he : (fun z => cut z u) = fun z =>
      (Iic u ×ˢ Ioi u).indicator 1 z + (Ioi u ×ˢ Iic u).indicator 1 z := by
    funext z
    simp [cut, indicator, and_comm]
  have hs : MeasurableSet (Iic u ×ˢ Ioi u) := measurableSet_Iic.prod measurableSet_Ioi
  have ht : MeasurableSet (Ioi u ×ˢ Iic u) := measurableSet_Ioi.prod measurableSet_Iic
  have h := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := u))
  rw [compl_Iic] at h
  have hi : Integrable (1 : ℝ × ℝ → ℝ) (μ.prod μ) := integrable_const _
  rw [he, integral_add (hi.indicator hs) (hi.indicator ht),
    integral_indicator_one hs, integral_indicator_one ht, measureReal_prod_prod,
    measureReal_prod_prod, ← h]
  ring

/-- Fubini's identity for the cumulative mass, including absolute integrability. -/
theorem energy_by_cuts (hμ : Integrable (fun x => x) μ) :
    Integrable (fun u => μ.real (Iic u) * (μ.real univ - μ.real (Iic u))) volume ∧
    E μ = 2 * ∫ u, μ.real (Iic u) * (μ.real univ - μ.real (Iic u)) := by
  have hi := cut_integrable hμ
  constructor
  · apply (hi.integral_prod_right.div_const 2).congr
    refine Eventually.of_forall fun u => ?_
    change (∫ z, cut z u ∂μ.prod μ) / 2 = _
    rw [cut_mass]
    ring
  · unfold E
    simp_rw [← cut_length]
    rw [integral_integral_swap hi, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (cut_mass μ))

/-- Horizontal length traversed at slopes at most u on the given chain. -/
noncomputable def cumulative (K : K2) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  volume.real {x | x ∈ Icc 0 (ht K) ∧ deriv f x ≤ u}

theorem cumulative_eq (K : K2) (f : ℝ → ℝ) (u : ℝ) :
    cumulative K f u = (slopes (ht K) f).real (Iic u) := by
  rw [measureReal_def, slopes, Measure.map_apply (measurable_deriv f) measurableSet_Iic,
    Measure.restrict_apply ((measurable_deriv f) measurableSet_Iic), inter_comm]
  rfl

private theorem chain_energy (K : K2) (f : ℝ → ℝ)
    (hi : Integrable (fun x => x) (slopes (ht K) f)) :
    Integrable (fun u => cumulative K f u * (ht K - cumulative K f u)) volume ∧
      E (slopes (ht K) f) = 2 * ∫ u, cumulative K f u * (ht K - cumulative K f u) := by
  have hm : (slopes (ht K) f).real univ = ht K := by
    rw [measureReal_def, slopes_mass, ENNReal.toReal_ofReal (ht_nonneg K)]
  simp_rw [cumulative_eq]
  simpa only [hm] using energy_by_cuts hi

/-- Lemma 3.3, p. 7, equation (3.3). The two end faces contribute their full
lengths. The formula includes all nonempty compact convex sets in the plane. -/
theorem cumulative_area (K : K2) :
    let w := ht K
    let p := cumulative K (lower K)
    let q := cumulative K (upper K)
    Integrable (fun u => p u * (w - p u) + q u * (w - q u)) volume ∧
      2 * area K = w * faceLength K + ∫ u, p u * (w - p u) + q u * (w - q u) := by
  dsimp only
  rcases (ht_nonneg K).eq_or_lt with h | h
  · have hc (f : ℝ → ℝ) (u : ℝ) : cumulative K f u = 0 := by
      rw [cumulative_eq]
      refine le_antisymm ?_ measureReal_nonneg
      refine (measureReal_mono (subset_univ _)).trans ?_
      rw [measureReal_def, slopes_mass, ← h]
      simp
    simp [hc, area_integral, ← h]
  obtain ⟨hl, el⟩ := chain_energy K _ (left_moment h)
  obtain ⟨hr, er⟩ := chain_energy K _ (right_moment h)
  refine ⟨hl.add hr, ?_⟩
  rw [area_formula h, integral_add hl hr, leftLaw, rightLaw, el, er]
  ring

end Papers.HeineShephard.Sections
