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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonShiftMeasure

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! The actual predictable L² restriction/translation operator for deterministic
restarts. It is built from real spacetime transport and the proved progressive
representative theorem; its representative, linearity and norm bound are proved. -/
noncomputable section
namespace LinearStochastic.CommonShiftH2
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.ENNReal
open CommonItoL2 CommonItoCLM
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The space of real L² processes for the predictable sigma algebra and the product of the time
and sample measures up to T. -/
abbrev Space (𝓕 : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) :=
  Lp ℝ 2 (((timeMeasureT T).prod μ).trim (predictable_le_prod 𝓕))

omit [SFinite μ] in
theorem ambient_memLp (T : ℝ≥0) (f : Space 𝓕 μ T) :
    MemLp (f : ℝ≥0 × Ω → ℝ) 2 ((timeMeasureT T).prod μ) :=
  by
    unfold MemLp
    rw [←eLpNorm_trim_ae (predictable_le_prod 𝓕) (Lp.aestronglyMeasurable f)]
    exact Lp.memLp f

/-- The predictable L² class of the translated process at time a + t for the shifted filtration
on the interval of length δ. -/
@[expose] def shift (a δ T : ℝ≥0) (h : a + δ ≤ T) (f : Space 𝓕 μ T) :
    Space (CommonTimeShift.filtration 𝓕 a) μ δ :=
  (CommonShiftMeasure.exists_shifted_predictable μ 𝓕 a δ T h
    (fun t ω ↦ f (t,ω))
    ((show IsStronglyPredictable 𝓕 (fun t ω ↦ f (t,ω)) from Lp.stronglyMeasurable
        f).isStronglyProgressive.isProgressive)
    (ambient_memLp T f)).choose

theorem shift_ae (a δ T : ℝ≥0) (h : a + δ ≤ T) (f : Space 𝓕 μ T) :
    (shift a δ T h f : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT δ).prod μ]
      (fun z ↦ f (a+z.1,z.2)) :=
  (CommonShiftMeasure.exists_shifted_predictable μ 𝓕 a δ T h
    (fun t ω ↦ f (t,ω))
    ((show IsStronglyPredictable 𝓕 (fun t ω ↦ f (t,ω)) from Lp.stronglyMeasurable
        f).isStronglyProgressive.isProgressive)
    (ambient_memLp T f)).choose_spec

theorem pull_ae (a δ T : ℝ≥0) (h : a + δ ≤ T)
    {f g : ℝ≥0 × Ω → ℝ} (he : f =ᵐ[(timeMeasureT T).prod μ] g) :
    (fun z : ℝ≥0 × Ω ↦ f (a+z.1,z.2)) =ᵐ[(timeMeasureT δ).prod μ]
      (fun z ↦ g (a+z.1,z.2)) :=
  ((CommonShiftMeasure.add_interval a δ).prod (MeasurePreserving.id μ)).quasiMeasurePreserving.ae
    (he.filter_mono (ae_mono (Measure.prod_mono (CommonShiftMeasure.interval_le a δ T h) le_rfl)))

theorem shift_add (a δ T : ℝ≥0) (h : a + δ ≤ T) (f g : Space 𝓕 μ T) :
    shift a δ T h (f+g) = shift a δ T h f + shift a δ T h g := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (Lp.stronglyMeasurable _)
  filter_upwards [shift_ae a δ T h (f+g),shift_ae a δ T h f,shift_ae a δ T h g,
    pull_ae a δ T h (ae_of_ae_trim (predictable_le_prod 𝓕) (Lp.coeFn_add f g)),
    ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 a))
      (Lp.coeFn_add (shift a δ T h f) (shift a δ T h g))] with z hs hf hg hadd hout
  rw [hs,hadd,hout]
  simp only [Pi.add_apply,hf,hg]

theorem shift_smul (a δ T : ℝ≥0) (h : a + δ ≤ T) (c : ℝ) (f : Space 𝓕 μ T) :
    shift a δ T h (c • f) = c • shift a δ T h f := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable
    (predictable_le_prod (CommonTimeShift.filtration 𝓕 a)) (Lp.stronglyMeasurable _)
  filter_upwards [shift_ae a δ T h (c • f),shift_ae a δ T h f,
    pull_ae a δ T h (ae_of_ae_trim (predictable_le_prod 𝓕) (Lp.coeFn_smul c f)),
    ae_of_ae_trim (predictable_le_prod (CommonTimeShift.filtration 𝓕 a))
      (Lp.coeFn_smul c (shift a δ T h f))] with z hs hf hsm hout
  rw [hs,hsm,hout]
  simp only [Pi.smul_apply,hf]

theorem shift_norm (a δ T : ℝ≥0) (h : a + δ ≤ T) (f : Space 𝓕 μ T) :
    ‖shift a δ T h f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
  rw [eLpNorm_trim_ae _ (Lp.aestronglyMeasurable _),eLpNorm_congr_ae (shift_ae a δ T h f)]
  have hs := (ambient_memLp T f).mono_measure
    (Measure.prod_mono (CommonShiftMeasure.interval_le a δ T h) le_rfl)
  change eLpNorm ((f : ℝ≥0 × Ω → ℝ) ∘ Prod.map (fun t ↦ a+t) id) 2 _ ≤ _
  rw [eLpNorm_comp_measurePreserving hs.aestronglyMeasurable
      ((CommonShiftMeasure.add_interval a δ).prod (MeasurePreserving.id μ)),
    eLpNorm_trim_ae _ (Lp.aestronglyMeasurable f)]
  exact eLpNorm_mono_measure f (Measure.prod_mono (CommonShiftMeasure.interval_le a δ T h) le_rfl)

/-- Genuine restart restriction as a continuous linear contraction. -/
@[expose]
def shiftCLM (a δ T : ℝ≥0) (h : a + δ ≤ T) :
    Space 𝓕 μ T →L[ℝ] Space (CommonTimeShift.filtration 𝓕 a) μ δ :=
  LinearMap.mkContinuous
    { toFun := shift a δ T h
      map_add' := shift_add a δ T h
      map_smul' := shift_smul a δ T h } 1
    (by intro f; change ‖shift a δ T h f‖ ≤
      1 * ‖f‖; simpa only [one_mul] using shift_norm a δ T h f)
end LinearStochastic.CommonShiftH2

end
end
end Papers.arxiv_2610_14975
