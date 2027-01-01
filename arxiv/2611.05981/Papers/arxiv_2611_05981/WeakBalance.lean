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

public import Papers.arxiv_2611_05981.WeakRatio

/-!
# Normalization of the exact change of measure
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : ProbabilityMeasure X} {a b f : X → ℝ} {C : ℝ}

/-- Conditional equality of the two acceptance weights tested against the
regularized reciprocals of the first one. -/
structure Balance (μ : ProbabilityMeasure X) (a b : X → ℝ) : Prop where
  ac : Continuous a
  bc : Continuous b
  ap : ∀ x, 0 ≤ a x
  bp : ∀ x, 0 ≤ b x
  strict : ∀ᵐ x ∂(μ : Measure X), 0 < a x
  equal : ∀ n, mean μ (smooth a b n) = mean μ (smooth a a n)

omit [CompactSpace X] in
theorem Balance.normal (h : Balance μ a b) :
    Tendsto (fun n ↦ mean μ (smooth a b n)) atTop (𝓝 1) := by
  simp only [h.equal]
  have ht : Tendsto (fun n ↦ mean μ (smooth a a n)) atTop (𝓝 (mean μ (fun _ ↦ 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (smooth_continuous h.ac h.ac n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [norm_eq_abs, abs_of_nonneg (smooth_pos h.ap h.ap n x)]
      exact smooth_self h.ap n x
    filter_upwards [h.strict] with x hx
    simpa only [div_self hx.ne'] using smooth_limit a a x
  rwa [mean_const] at ht

theorem Balance.finite (h : Balance μ a b) :
    Integrable (fun x ↦ b x / a x) (μ : Measure X) := by
  have he (n : ℕ) : mean μ (smooth a b n) ≤ 1 := by
    rw [h.equal]
    exact (mean_abs μ (fun x ↦ (abs_of_nonneg (smooth_pos h.ap h.ap n x)).trans_le
      (smooth_self h.ap n x))).trans' (le_abs_self _)
  have hg := (h.bc.measurable.div h.ac.measurable).ennreal_ofReal
  have hi := (cost_bound zero_le_one hg (smooth_continuous h.ac h.bc)
    (smooth_pos h.ap h.bp) he (fun x ↦ ENNReal.tendsto_ofReal (smooth_limit a b x))).2.1
  simpa only [Pi.div_apply, ENNReal.toReal_ofReal (div_nonneg (h.bp _) (h.ap _))] using hi

theorem Balance.total (h : Balance μ a b) :
    mean μ (fun x ↦ b x / a x) = 1 := by
  refine tendsto_nhds_unique ?_ h.normal
  refine tendsto_integral_of_dominated_convergence (fun x ↦ b x / a x)
    (fun n ↦ (smooth_continuous h.ac h.bc n).aestronglyMeasurable) h.finite
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall (smooth_limit a b))
  rw [norm_eq_abs, abs_of_nonneg (smooth_pos h.ap h.bp n x)]
  exact smooth_le h.ap h.bp n x

/-- Bounded observables may be discontinuous where the density vanishes
or the prior acceptance probability is zero. -/
structure Score (a b f : X → ℝ) (C : ℝ) : Prop where
  bound : ∀ x, |f x| ≤ C
  regular : ∀ x, a x ≠ 0 → b x ≠ 0 → ContinuousAt f x
  measurable : Measurable f

omit [CompactSpace X] [OpensMeasurableSpace X] in
theorem Score.continuous (hf : Score a b f C) (ha : Continuous a) (hb : Continuous b)
    (n : ℕ) : Continuous (fun x ↦ smooth a b n x * f x) := by
  refine continuous_vanishing (smooth_continuous ha hb n) hf.bound fun x hx ↦
    hf.regular x (fun h ↦ hx ?_) (fun h ↦ hx ?_)
  · simp [smooth, h, inverse]
  simp [smooth, h]

theorem Balance.weighted (h : Balance μ a b) (hf : Score a b f C) :
    Integrable (fun x ↦ b x / a x * f x) (μ : Measure X) := by
  refine (h.finite.mul_const C).mono'
    ((h.bc.measurable.div h.ac.measurable).mul hf.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (h.bp x) (h.ap x))]
  exact mul_le_mul_of_nonneg_left (hf.bound x) (div_nonneg (h.bp x) (h.ap x))

theorem Balance.difference (h : Balance μ a b) (hf : Score a b f C) (n : ℕ) :
    |mean μ (fun x ↦ b x / a x * f x) - mean μ (fun x ↦ smooth a b n x * f x)| ≤
      (1 - mean μ (smooth a b n)) * C := by
  have hi := integrable μ (smooth_continuous h.ac h.bc n)
  unfold mean
  rw [← integral_sub (h.weighted hf) (integrable μ (hf.continuous h.ac h.bc n)),
    ← show (∫ x, b x / a x ∂(μ : Measure X)) = 1 from h.total,
    ← integral_sub h.finite hi, ← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((h.weighted hf).sub (integrable μ (hf.continuous h.ac h.bc n))).abs
    ((h.finite.sub hi).mul_const _) fun x ↦ ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (smooth_le h.ap h.bp n x))]
  exact mul_le_mul_of_nonneg_left (hf.bound x) (sub_nonneg.mpr (smooth_le h.ap h.bp n x))
variable {I : Type} {l : Filter I} {ν : I → ProbabilityMeasure X}

/-- Test formulation of weak convergence, without a metrizability requirement. -/
@[expose] def Converges (ν : I → ProbabilityMeasure X) (l : Filter I)
    (μ : ProbabilityMeasure X) :=
  ∀ g : X → ℝ, Continuous g → Tendsto (fun i ↦ mean (ν i) g) l (𝓝 (mean μ g))

omit [CompactSpace X] [OpensMeasurableSpace X] in
theorem balance_limit [l.NeBot] (h : Converges ν l μ) (hv : ∀ i, Balance (ν i) a b)
    (hp : ∀ᵐ x ∂(μ : Measure X), 0 < a x) : Balance μ a b := by
  obtain ⟨i⟩ := nonempty_of_neBot l
  have hi := hv i
  refine ⟨hi.ac, hi.bc, hi.ap, hi.bp, hp, fun n ↦ ?_⟩
  refine tendsto_nhds_unique (h _ (smooth_continuous hi.ac hi.bc n)) ?_
  exact (h _ (smooth_continuous hi.ac hi.ac n)).congr'
    (Eventually.of_forall fun j ↦ ((hv j).equal n).symm)

theorem Balance.converges (h : Balance μ a b) (hv : ∀ i, Balance (ν i) a b)
    (hm : Converges ν l μ) (hf : Score a b f C) :
    Tendsto (fun i ↦ mean (ν i) (fun x ↦ b x / a x * f x)) l
      (𝓝 (mean μ fun x ↦ b x / a x * f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub h.normal).mul_const C
  rw [sub_self, zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  have hc := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hm _ (smooth_continuous h.ac h.bc n))).mul_const C
  have hsmall := hc.eventually (gt_mem_nhds (show (1 - mean μ (smooth a b n)) * C < ε / 3 by
    linarith))
  have hclose := Metric.tendsto_nhds.mp (hm _ (hf.continuous h.ac h.bc n)) (ε / 3)
    (by positivity)
  filter_upwards [hsmall, hclose] with i hi he
  rw [Real.dist_eq] at he ⊢
  refine (abs_sub_le _ (mean (ν i) (fun x ↦ smooth a b n x * f x)) _).trans_lt ?_
  refine (add_le_add ((hv i).difference hf n)
    (abs_sub_le _ (mean μ (fun x ↦ smooth a b n x * f x)) _)).trans_lt ?_
  have hd := h.difference hf n
  rw [abs_sub_comm] at hd
  linarith only [hd, hn, hi, he, hε]

end

end

end Papers.arxiv_2611_05981.Weak
