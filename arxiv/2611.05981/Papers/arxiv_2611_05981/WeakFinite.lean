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

public import Papers.arxiv_2611_05981.PinTuple
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite experiments viewed as probability measures
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

variable {A X Y : Type} [Fintype A] [MeasurableSpace X] [MeasurableSpace Y]

/-- Embed a finite experiment by its observed value, merging equal observations. -/
@[expose] def pack (p : CoreLaw.Dist A) (v : A → X) : ProbabilityMeasure X :=
  ⟨∑ a, ENNReal.ofReal (p.wt a) • Measure.dirac (v a), by
    constructor
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.pos i), p.total, ENNReal.ofReal_one]⟩

/-- Expectation of a real function. -/
@[expose] def mean (μ : ProbabilityMeasure X) (f : X → ℝ) :=
  ∫ x, f x ∂(μ : Measure X)

theorem mean_pack [MeasurableSingletonClass X] (p : CoreLaw.Dist A) (v : A → X) (f : X → ℝ) :
    mean (pack p v) f = E p (fun a ↦ f (v a)) := by
  change (∫ x, f x ∂(∑ a, ENNReal.ofReal (p.wt a) • Measure.dirac (v a))) = _
  rw [integral_finsetSum_measure, E]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (p.pos _)]
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem mean_abs (μ : ProbabilityMeasure X) {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |mean μ f| ≤ C := by
  simpa only [mean, norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (f := f) (C := C) (Eventually.of_forall fun x ↦ by simpa only [norm_eq_abs] using h x))

theorem mean_const (μ : ProbabilityMeasure X) (c : ℝ) : mean μ (fun _ ↦ c) = c := by
  simp [mean]

theorem mean_map (μ : ProbabilityMeasure X) {v : X → Y} (hv : Measurable v) {f : Y → ℝ}
    (hf : Measurable f) :
    mean (μ.map v) f = mean μ (fun x ↦ f (v x)) :=
  integral_map hv.aemeasurable hf.aestronglyMeasurable

theorem mean_scale (μ : ProbabilityMeasure X) (c : ℝ) (f : X → ℝ) :
    mean μ (fun x ↦ c * f x) = c * mean μ f :=
  integral_const_mul c _

section Compact

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {f g : X → ℝ}

theorem integrable (μ : ProbabilityMeasure X) (hf : Continuous f) :
    Integrable f (μ : Measure X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_add (μ : ProbabilityMeasure X) (hf : Continuous f) (hg : Continuous g) :
    mean μ (fun x ↦ f x + g x) = mean μ f + mean μ g :=
  integral_add (integrable μ hf) (integrable μ hg)

theorem mean_sub (μ : ProbabilityMeasure X) (hf : Continuous f) (hg : Continuous g) :
    mean μ (fun x ↦ f x - g x) = mean μ f - mean μ g :=
  integral_sub (integrable μ hf) (integrable μ hg)

theorem mean_diff (μ : ProbabilityMeasure X) (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (he : ∀ x, |f x - g x| ≤ ε) : |mean μ f - mean μ g| ≤ ε := by
  rw [← mean_sub μ hf hg]
  exact mean_abs μ he

theorem continuous_mean (hf : Continuous f) : Continuous (fun μ : ProbabilityMeasure X ↦
    mean μ f) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(X, ℝ))

theorem mean_tendsto {I : Type} {l : Filter I} {ν : I → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto ν l (𝓝 μ)) (hf : Continuous f) :
    Tendsto (fun i ↦ mean (ν i) f) l (𝓝 (mean μ f)) :=
  (continuous_mean hf).continuousAt.tendsto.comp h

end Compact

end

end

end Papers.arxiv_2611_05981.Weak
