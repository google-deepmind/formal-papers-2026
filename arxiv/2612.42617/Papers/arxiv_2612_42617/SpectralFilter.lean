/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.MeasurementStatements
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Measurable spectral filters

For a Borel scalar filter, the functional calculus of a real symmetric matrix is
measurable in the entries. This includes hard thresholds at repeated eigenvalues.
-/

@[expose] public section

open Filter MeasureTheory Matrix Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Every real scalar function is continuous on the finite spectrum of a real matrix. -/
theorem continuousOn_matrixSpectrum (f : ℝ → ℝ) (M : Covariance p) :
    ContinuousOn f (spectrum ℝ M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

private lemma tendsto_matrixCFC {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (f t))) (M : Covariance p) :
    Tendsto (fun k => cfc (F k) M) atTop (𝓝 (cfc f M)) := by
  apply tendsto_cfc_fun _ (Eventually.of_forall fun k => continuousOn_matrixSpectrum (F k) M)
  intro u hu
  apply (M.finite_real_spectrum.eventually_all).2
  intro t _
  have ht := h t
  rw [nhds_eq_comap_uniformity, tendsto_comap_iff] at ht
  exact ht hu

private abbrev HermitianMatrices (p : ℕ) := {M : Covariance p // M.IsHermitian}

private def SpectrallyMeasurable (p : ℕ) (f : ℝ → ℝ) : Prop :=
  Measurable (fun M : HermitianMatrices p => cfc f M.val)

private lemma spectral_cont {f : ℝ → ℝ} (h : Continuous f) : SpectrallyMeasurable p f :=
  (Continuous.cfc_of_mem_nhdsSet f (s := univ) univ_mem continuous_subtypeVal
    (fun M : HermitianMatrices p => M.property.isSelfAdjoint) h.continuousOn).measurable

private lemma spectral_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ k, SpectrallyMeasurable p (F k))
    (h : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (f t))) : SpectrallyMeasurable p f :=
  measurable_of_tendsto_metrizable hF <| tendsto_pi_nhds.mpr fun M => tendsto_matrixCFC h M.val

private lemma spectral_add {f g : ℝ → ℝ}
    (hf : SpectrallyMeasurable p f) (hg : SpectrallyMeasurable p g) :
    SpectrallyMeasurable p (fun t => f t + g t) := by
  unfold SpectrallyMeasurable at *
  simpa only [Pi.add_def, cfc_add _ _ _ (continuousOn_matrixSpectrum _ _)
    (continuousOn_matrixSpectrum _ _)]
    using hf.add hg

private lemma spectral_scale (c : ℝ) {f : ℝ → ℝ} (hf : SpectrallyMeasurable p f) :
    SpectrallyMeasurable p (fun t => c * f t) := by
  unfold SpectrallyMeasurable at *
  simpa only [Pi.smul_def, cfc_const_mul _ _ _ (continuousOn_matrixSpectrum
    _ _)] using hf.const_smul c

private noncomputable def ind (s : Set ℝ) := s.indicator fun _ => (1 : ℝ)

private lemma spectral_compl {s : Set ℝ} (h : SpectrallyMeasurable p (ind s)) :
    SpectrallyMeasurable p (ind sᶜ) := by
  have hfun : ind sᶜ = fun t => 1 + (-1) * ind s t := by
    funext t
    by_cases ht : t ∈ s <;> simp [ind, ht]
  rw [hfun]
  exact spectral_add (spectral_cont continuous_const) (spectral_scale (-1) h)

private lemma spectral_closed {s : Set ℝ} (hs : IsClosed s) : SpectrallyMeasurable p (ind s) := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have h := thickenedIndicator_tendsto_indicator_closure hr
    tendsto_one_div_add_atTop_nhds_zero_nat s
  apply spectral_limit (F := fun k t => (thickenedIndicator (hr k) s t : ℝ))
  · intro k
    exact spectral_cont (NNReal.continuous_coe.comp (thickenedIndicator (hr k) s).continuous)
  · intro t
    have ht := NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_pi_nhds.mp h t)
    by_cases hm : t ∈ s <;> simpa [hs.closure_eq, ind, hm, Function.comp_def] using ht

private lemma spectral_indicator {s : Set ℝ} (hs : MeasurableSet s) :
    SpectrallyMeasurable p (ind s) := by
  classical
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen u hu =>
    simpa only [compl_compl] using spectral_compl (p := p) (spectral_closed hu.isClosed_compl)
  | compl t _ h => exact spectral_compl h
  | iUnion F hdis _ hF =>
    let g (k : ℕ) := ∑ i ∈ Finset.range k, ind (F i)
    apply spectral_limit (F := g)
    · intro k
      induction k with
      | zero => simpa [g, Pi.zero_def] using (spectral_cont (p :=
          p) (continuous_const (y := (0 : ℝ))))
      | succ k ih => simpa [g, Finset.sum_range_succ, Pi.add_def] using spectral_add ih (hF k)
    · intro t
      by_cases ht : t ∈ ⋃ i, F i
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        apply tendsto_atTop_of_eventually_const (i₀ := j + 1)
        intro k hk
        have hjk : j ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        simp only [g, Finset.sum_apply, ind, indicator_of_mem ht]
        rw [Finset.sum_eq_single_of_mem j hjk]
        · simp [hj]
        · intro i _ hij
          apply indicator_of_notMem
          exact fun hi => (Set.disjoint_left.mp (hdis hij)) hi hj
      · have hn (i : ℕ) : t ∉ F i := fun h => ht (mem_iUnion.mpr ⟨i, h⟩)
        simp [g, ind, Finset.sum_apply, ht, hn]

private lemma spectral_simple (f : SimpleFunc ℝ ℝ) : SpectrallyMeasurable p f := by
  classical
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    convert spectral_scale (p := p) c (spectral_indicator hs) using 1
    funext t
    by_cases ht : t ∈ s <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, ind, ht]
  | add _ hf hg => exact spectral_add hf hg

/-- Every finite real Borel filter defines a measurable map on a measurable
family of real symmetric matrices, including at repeated eigenvalues. -/
theorem measurable_matrixSpectralFilter {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Covariance p} (hM : Measurable M) (hH : ∀ x, (M x).IsHermitian)
    {f : ℝ → ℝ} (hf : Measurable f) : Measurable (fun x => cfc f (M x)) := by
  have h := hf.stronglyMeasurable
  have hm : SpectrallyMeasurable p f :=
    spectral_limit (fun k => spectral_simple (h.approx k)) h.tendsto_approx
  exact hm.comp (hM.subtype_mk (h := hH))

/-- Iterated Tikhonov eigenvalue response before thresholding. -/
noncomputable def iteratedTikhonovResponse (q : ℕ) (r t : ℝ) : ℝ :=
  1 - (r / (t + r)) ^ q

/-- The qualification inequality, with constant one, up to and including the
endpoint at twice the iteration count. It applies before thresholding. -/
theorem iteratedTikhonov_qualification (q : ℕ) {r t ν : ℝ} (hr : 0 < r)
    (ht : 0 ≤ t) (hν : 0 ≤ ν) (hq : ν ≤ 2 * (q : ℝ)) :
    t ^ ν * (1 - iteratedTikhonovResponse q r t) ^ 2 ≤ r ^ ν := by
  let a := r / (t + r)
  have hden : 0 < t + r := by linarith
  have ha : 0 < a := div_pos hr hden
  have ha1 : a ≤ 1 := (div_le_one hden).2 (by linarith)
  have hta : t * a ≤ r := by
    change t * (r / (t + r)) ≤ r
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [sq_nonneg r]
  have hres : 1 - iteratedTikhonovResponse q r t = a ^ q := by
    unfold iteratedTikhonovResponse a
    ring
  rw [hres, ← pow_mul, ← Real.rpow_natCast]
  push_cast
  calc
    t ^ ν * a ^ ((q : ℝ) * 2) ≤ t ^ ν * a ^ ν :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith))
        (Real.rpow_nonneg ht _)
    _ = (t * a) ^ ν := (Real.mul_rpow ht ha.le).symm
    _ ≤ r ^ ν := Real.rpow_le_rpow (mul_nonneg ht ha.le) hta hν

/-- Scalar filter in the paper: iterated Tikhonov above an inclusive cutoff.
Real division makes the value at zero equal to zero. -/
noncomputable def thresholdTikhonov (q : ℕ) (r cutoff t : ℝ) : ℝ :=
  if cutoff ≤ t then iteratedTikhonovResponse q r t / t else 0

@[fun_prop] theorem measurable_thresholdTikhonov (q : ℕ) (r cutoff : ℝ) :
    Measurable (thresholdTikhonov q r cutoff) := by
  unfold thresholdTikhonov iteratedTikhonovResponse
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

@[simp] theorem thresholdTikhonov_zero (q : ℕ) (r cutoff : ℝ) :
    thresholdTikhonov q r cutoff 0 = 0 := by simp [thresholdTikhonov]

/-- Multiplying the shrinkage by its eigenvalue recovers the specified
thresholded response, including at zero when the regularization is positive. -/
theorem thresholdTikhonov_response (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff t : ℝ) :
    t * thresholdTikhonov q r cutoff t =
      if cutoff ≤ t then iteratedTikhonovResponse q r t else 0 := by
  by_cases ht : t = 0
  · subst t
    simp [iteratedTikhonovResponse, hr.ne']
  · by_cases hc : cutoff ≤ t <;> simp [thresholdTikhonov, hc]
    field_simp

/-- For the thresholded rule, small discarded eigenvalues cost at most the
cutoff to the smoothness power. On the retained range the usual qualification
bound applies. -/
theorem thresholdTikhonov_qualification (q : ℕ) {r t cutoff ν : ℝ} (hr : 0 < r)
    (ht : 0 ≤ t) (hν : 0 ≤ ν) (hq : ν ≤ 2 * (q : ℝ)) :
    t ^ ν * (1 - t * thresholdTikhonov q r cutoff t) ^ 2 ≤ max (r ^ ν) (cutoff ^ ν) := by
  rw [thresholdTikhonov_response q hr]
  by_cases hc : cutoff ≤ t
  · simp only [hc, ↓reduceIte]
    exact (iteratedTikhonov_qualification q hr ht hν hq).trans (le_max_left _ _)
  · simp only [hc, ↓reduceIte, sub_zero, one_pow, mul_one]
    exact (Real.rpow_le_rpow ht (le_of_not_ge hc) hν).trans (le_max_right _ _)

end Papers.arxiv_2612_42617
