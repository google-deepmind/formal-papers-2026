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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonShiftSimple

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Actual deterministic-restart compatibility of the constructed continuous
Itô operator, proved first on increment sums and then on their dense L² domain. -/
noncomputable section
namespace LinearStochastic.CommonShiftIntegral
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.ENNReal
open CommonItoL2 CommonItoCLM CommonItoProcess CommonItoProcessGeneral CommonShiftSimple
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  [CommonItoIsometry.ForwardIndependent W 𝓕 μ]
  (hW : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))

omit [CommonItoIsometry.ForwardIndependent W 𝓕 μ] in
/-- The actual predictable restriction CLM sends a simple embedding to its
literal restarted finite-interval process. -/
theorem shift_simpleAssembly (a δ : ℝ≥0) (V : TBoundedSP (𝓕 := 𝓕) (a + δ) hWm) :
    CommonShiftH2.shiftCLM a δ (a+δ) le_rfl (simpleAssemblyT (𝓕:=𝓕) (μ:=μ) (a+δ) hWm V) =
      simpleAssemblyT (𝓕:=CommonTimeShift.filtration 𝓕 a) (μ:=μ) δ (shiftedMeas hWm a)
        (simpleShift hWm a δ V) := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (Lp.stronglyMeasurable _)
  have hf := ae_of_ae_trim (predictable_le_prod 𝓕)
    (memLp_uncurry_trim_T (𝓕:=𝓕) (μ:=μ) (a+δ) hWm V.val).coeFn_toLp
  have hg := ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 a))
    (memLp_uncurry_trim_T (𝓕:=CommonTimeShift.filtration 𝓕 a) (μ:=μ) δ (shiftedMeas hWm a)
      (simpleShift hWm a δ V).val).coeFn_toLp
  change (simpleAssemblyT (𝓕:=CommonTimeShift.filtration 𝓕 a) (μ:=μ) δ (shiftedMeas hWm a)
    (simpleShift hWm a δ V) : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT δ).prod μ]
      Function.uncurry (simpleShift hWm a δ V).val at hg
  have ht : ∀ᵐ t ∂timeMeasureT δ, 0 < t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ht.1
  filter_upwards [CommonShiftH2.shift_ae a δ (a+δ) le_rfl
      (simpleAssemblyT (𝓕:=𝓕) (μ:=μ) (a+δ) hWm V),
    CommonShiftH2.pull_ae a δ (a+δ) le_rfl hf,hg,
    Measure.quasiMeasurePreserving_fst.ae ht] with z hs hf hg ht
  exact hs.trans (hf.trans (by simpa only [Function.uncurry,trimMeasureT,CommonShiftH2.Space] using
    (simpleShift_coe hWm a δ V ht z.2).symm.trans hg.symm))

/-- The restarted finite integral is the full original finite integral minus
its genuine stopped integral at the restart time. -/
theorem itoAssembly_shift (a δ : ℝ≥0) (V : TBoundedSP (𝓕 := 𝓕) (a + δ) hWm) :
    itoAssemblyT (𝓕:=CommonTimeShift.filtration 𝓕 a) (CommonTimeShift.preBrownian hW a)
      δ (shiftedMeas hWm a) (simpleShift hWm a δ V) =
      itoAssemblyT (𝓕:=𝓕) hW (a+δ) hWm V - itoSimpleProcessLp hW hWm V.val a := by
  apply Lp.ext
  have h1 := (memLp_itoSimple (CommonTimeShift.preBrownian hW a) (shiftedMeas hWm a)
    (simpleShift hWm a δ V).val).coeFn_toLp
  have h2 := (memLp_itoSimple hW hWm V.val).coeFn_toLp
  have h3 := (memLp_itoSimpleProcess hW hWm V.val a).coeFn_toLp
  filter_upwards [h1,h2,h3,Lp.coeFn_sub (itoAssemblyT (𝓕:=𝓕) hW (a+δ) hWm V)
    (itoSimpleProcessLp hW hWm V.val a)] with ω h1 h2 h3 hs
  rw [hs,Pi.sub_apply]
  exact h1.trans ((itoSimple_shift hWm a δ V ω).trans (congrArg₂ (·-·) h2.symm h3.symm))

/-- The true continuous Itô operators satisfy deterministic restart for every
predictable L² integrand. No compatibility is an axiom or structure field. -/
theorem integral_shift (a δ : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) (a + δ) hWm)) :
    itoIntegralCLMT (𝓕:=CommonTimeShift.filtration 𝓕 a) (CommonTimeShift.preBrownian hW a)
      δ (shiftedMeas hWm a) (CommonShiftH2.shiftCLM a δ (a+δ) le_rfl f) =
      itoIntegralCLMT (𝓕:=𝓕) hW (a+δ) hWm f - itoProcessCLM hW (a+δ) a hWm f := by
  refine (simpleAssembly_T_denseRange (𝓕:=𝓕) (μ:=μ) (a+δ) hWm).induction_on f
    (isClosed_eq ((itoIntegralCLMT (𝓕:=CommonTimeShift.filtration 𝓕 a)
      (CommonTimeShift.preBrownian hW a) δ (shiftedMeas hWm a)).continuous.comp
        (CommonShiftH2.shiftCLM (𝓕:=𝓕) (μ:=μ) a δ (a+δ) le_rfl).continuous)
      ((itoIntegralCLMT (𝓕:=𝓕) hW (a+δ) hWm).continuous.sub
        (itoProcessCLM hW (a+δ) a hWm).continuous)) ?_
  intro V
  rw [shift_simpleAssembly hWm a δ V,itoIntegralCLM_T_simpleAssembly_T,
    itoIntegralCLM_T_simpleAssembly_T,itoProcessCLM_simpleAssembly_T]
  exact itoAssembly_shift hW hWm a δ V
end LinearStochastic.CommonShiftIntegral

end
end
end Papers.arxiv_2610_14975
