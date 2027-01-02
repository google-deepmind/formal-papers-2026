/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOverlapConcentration
public import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Tactic

/-! # Posterior averaging for the original and centered observation laws -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

/-- On varying probability spaces, a measurable loss between zero and one that tends to
zero in probability also tends to zero in mean. -/
theorem trueOverlap_mean_of_bounded_tendsToZero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (R : ∀ n, Ω n → ℝ)
    (hR : ∀ n, Measurable (R n)) (hu : ∀ n ω, R n ω ∈ Icc (0:ℝ) 1)
    (hP : TendsToZeroInProbability P R) :
    Tendsto (fun n ↦ ∫ ω, R n ω ∂P n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U (n : ℕ) := {ω | ε/2 ≤ |R n ω|}
  have hm n : MeasurableSet (U n) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hR n))
  have htail := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (U n))).2
    (hP _ (half_pos hε))
  filter_upwards [htail.eventually_lt_const (half_pos hε)] with n hn
  have hi := Integrable.of_bound (μ := P n) (hR n).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hu n ω).1] using (hu n ω).2)
  let I := (U n).indicator (fun _ ↦ (1:ℝ))
  have hii : Integrable I (P n) := (integrable_const _).indicator (hm n)
  have hd : (∫ ω, R n ω ∂P n) ≤ ∫ ω, ε/2 + I ω ∂P n := by
    apply integral_mono hi ((integrable_const _).add hii)
    intro ω
    change R n ω ≤ ε/2 + I ω
    by_cases hw : ω ∈ U n
    · simpa only [I, indicator_of_mem hw] using (show R n ω ≤ ε/2+1 by linarith [(hu n ω).2])
    · simpa only [I, indicator_of_notMem hw, add_zero] using
        (le_abs_self (R n ω)).trans (le_of_not_ge hw)
  rw [integral_add (integrable_const _) hii] at hd
  simp [I, integral_indicator (hm n)] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ (hu n ω).1)]
  change (P n).real (U n) < ε/2 at hn
  linarith

/-- Averaging a measurable bounded loss under the posterior of the chosen observations
recovers its expectation under the joint law of the raw data and the true directions. -/
theorem trueOverlap_posterior_averaging (n p q : ℕ) (ρ : ℝ) (c : Bool) (hn : 0 < n)
    (f : SphericalSample n p q × SphericalParameters p q → ℝ) (hf : Measurable f)
    (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ d, ∫ θ, f (sphericalAnalysisSample c d,θ) ∂sphericalOverlapPosterior c n p q ρ d
      ∂sphericalDataLaw n p q ρ) =
      ∫ z, f (sphericalAnalysisSample c z.1,z.2) ∂J[n,p,q,ρ] := by
  cases c with
  | false =>
    simp only [sphericalAnalysisSample_false, sphericalOverlapPosterior, Prod.mk.eta]
    exact Measure.integral_condKernel (Integrable.of_bound hf.aestronglyMeasurable 1
      (.of_forall hb))
  | true =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let ν := sphericalCenteredJointLaw m p q ρ
    let T := @sphericalAnalysisSample (m+1) p q true
    let G := fun d ↦ ∫ θ, f (d,θ) ∂ν.condKernel d
    have hG : Measurable G := hf.stronglyMeasurable.integral_kernel_prod_right'.measurable
    have hm := spherical_centering_measurePreserving m p q ρ
    have hm' : Measurable (Prod.map T (id : SphericalParameters p q → _)) :=
      (measurable_sphericalAnalysisSample (m+1) p q true).prodMap measurable_id
    change (∫ d, G (T d) ∂sphericalDataLaw _ p q ρ) = _
    calc
      _ = ∫ d, G d ∂ν.fst := by
        rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hG.aestronglyMeasurable]
      _ = ∫ z, f z ∂ν := Measure.integral_condKernel
        (Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall hb))
      _ = _ := integral_map hm'.aemeasurable hf.aestronglyMeasurable

/-- The conditional integral of a jointly measurable loss is measurable in the raw data
even when the posterior conditions only on the centered observations. -/
theorem measurable_trueOverlap_posterior_integral (n p q : ℕ) (ρ : ℝ) (c : Bool)
    (f : SphericalSample n p q × SphericalParameters p q → ℝ) (hf : Measurable f) :
    Measurable (fun d ↦ ∫ θ, f (sphericalAnalysisSample c d,θ)
      ∂sphericalOverlapPosterior c n p q ρ d) := by
  cases c with
  | false =>
    simpa only [sphericalOverlapPosterior,sphericalAnalysisSample_false] using
      (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := (J[n,p,q,ρ]).condKernel)).measurable
  | true =>
    cases n with
    | zero =>
      exact Subsingleton.measurable
    | succ m =>
      exact (hf.stronglyMeasurable.integral_kernel_prod_right'
        (κ := (sphericalCenteredJointLaw m p q ρ).condKernel)).measurable.comp
          (measurable_sphericalAnalysisSample _ _ _ true)

end Papers.arxiv_2612_50207
