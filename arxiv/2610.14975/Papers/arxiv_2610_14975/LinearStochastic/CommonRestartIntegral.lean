module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.CommonShiftIntegral
public import Papers.arxiv_2610_14975.LinearStochastic.CommonHorizonRestriction

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Restart compatibility for all times and arbitrary containing horizons. -/
noncomputable section
namespace LinearStochastic.CommonRestartIntegral
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.ENNReal
open CommonItoL2 CommonItoCLM CommonItoProcessGeneral CommonShiftSimple CommonShiftH2
open CommonHorizonRestriction
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  [CommonItoIsometry.ForwardIndependent W 𝓕 μ]
  (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))

omit [CommonItoIsometry.ForwardIndependent W 𝓕 μ] in
/-- Prefix restriction and actual translation agree as predictable L² classes. -/
theorem shift_restriction (a δ T : ℝ≥0) (h : a + δ ≤ T)
    (f : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hWm)) :
    shiftCLM a δ (a+δ) le_rfl (restriction hWm h f) = shiftCLM a δ T h f := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (Lp.stronglyMeasurable _)
  have hr := ae_of_ae_trim (predictable_le_prod 𝓕) (restriction_ae hWm h f)
  filter_upwards [shift_ae a δ (a+δ) le_rfl (restriction hWm h f),shift_ae a δ T h f,
    pull_ae a δ (a+δ) le_rfl hr] with z hl hr he
  exact hl.trans (he.trans hr.symm)

/-- General-horizon terminal restart identity for the actual Itô integrals. -/
theorem terminal_restart (a δ T : ℝ≥0) (h : a + δ ≤ T)
    (f : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hWm)) :
    itoIntegralCLMT (𝓕:=CommonTimeShift.filtration 𝓕 a) (CommonTimeShift.preBrownian hW a)
      δ (shiftedMeas hWm a) (shiftCLM a δ T h f) =
      itoProcessCLM hW T (a+δ) hWm f - itoProcessCLM hW T a hWm f := by
  rw [←shift_restriction hWm a δ T h f,CommonShiftIntegral.integral_shift hW hWm,
    terminal_restriction hW hWm h,process_restriction hW hWm (show a ≤
      a+δ from le_add_right le_rfl) h]

omit [CommonItoIsometry.ForwardIndependent W 𝓕 μ] in
/-- Stopping a translated integrand shortens only its horizon, not its actual
values. Both sides represent precisely f(a+s,ω). -/
theorem restriction_shift (a δ T s : ℝ≥0) (h : a + δ ≤ T) (hs : s ≤ δ)
    (f : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hWm)) :
    restriction (𝓕:=CommonTimeShift.filtration 𝓕 a) (shiftedMeas hWm a) hs
      (shiftCLM a δ T h f) = shiftCLM a s T ((add_le_add le_rfl hs).trans h) f := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (Lp.stronglyMeasurable _)
  have hr := ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 a))
    (restriction_ae (𝓕:=CommonTimeShift.filtration 𝓕 a) (shiftedMeas hWm a) hs (shiftCLM a δ T h f))
  have hm : (timeMeasureT s).prod μ ≤ (timeMeasureT δ).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (by intro t ht; exact ⟨ht.1,
        ht.2.trans hs⟩) le_rfl) le_rfl
  filter_upwards [hr,(shift_ae a δ T h f).filter_mono (ae_mono hm),
    shift_ae a s T ((add_le_add le_rfl hs).trans h) f] with z hr hd hs
  exact hr.trans (hd.trans hs.symm)

/-- Every restarted process time is the corresponding original increment, as
an equality in actual sample L². The proof never interchanges arbitrary null sets. -/
theorem process_restart (a δ T s : ℝ≥0) (h : a + δ ≤ T) (hs : s ≤ δ)
    (f : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hWm)) :
    itoProcessCLM (𝓕:=CommonTimeShift.filtration 𝓕 a) (CommonTimeShift.preBrownian hW a)
      δ s (shiftedMeas hWm a) (shiftCLM a δ T h f) =
      itoProcessCLM hW T (a+s) hWm f - itoProcessCLM hW T a hWm f := by
  have ht := terminal_restriction (𝓕:=CommonTimeShift.filtration 𝓕 a)
    (CommonTimeShift.preBrownian hW a) (shiftedMeas hWm a) hs (shiftCLM a δ T h f)
  rw [restriction_shift hWm a δ T s h hs f] at ht
  exact ht.symm.trans (terminal_restart hW hWm a s T ((add_le_add le_rfl hs).trans h) f)
end LinearStochastic.CommonRestartIntegral

end
end
end Papers.arxiv_2610_14975
