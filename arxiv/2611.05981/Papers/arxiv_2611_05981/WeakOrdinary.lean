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

public import Papers.arxiv_2611_05981.WeakMixture
public import Papers.arxiv_2611_05981.WeakLower
public import Papers.arxiv_2611_05981.WeakStationary

/-!
# Ordinary output measures for arbitrary calibrated inputs
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary

variable {d : ℕ} {D C : ℝ} {μ : ProbabilityMeasure Observation}

/-- Hypotheses on the input of Definition 6.3. -/
structure PriorPair (μ : ProbabilityMeasure Observation) : Prop where
  prior : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1
  aligned : Calibrated μ

namespace PriorPair

variable (h : PriorPair μ)

include h in
theorem approximate :
    Tendsto (fun n ↦ experiment ((grid n).signal μ h.prior h.aligned)) atTop (𝓝 μ) :=
  grid_limit μ

include h in
theorem balance (hd : 0 < d) (N : ℕ) :
    Balance (starLaw μ d N) (mass pre) (mass post) :=
  star_balance hd N h.approximate h.prior

/-- The output sample before averaging over the Poisson degree. -/
@[expose] def branch (h : PriorPair μ) (hd : 0 < d) (N : ℕ) : WeightedSample Observation where
  Space := Trial d N
  law := starLaw μ d N
  density z := mass post z / mass pre z
  pos z := div_nonneg ((h.balance hd N).bp z) ((h.balance hd N).ap z)
  measurable :=
    (mass_continuous continuous_post).measurable.div (mass_continuous continuous_pre).measurable
  finite := (h.balance hd N).finite
  read := output
  observable := (ratio_measurable continuous_pre).prodMk (ratio_measurable continuous_post)

theorem sum_one (hd : 0 < d) (D : ℝ) :
    HasSum (fun N ↦ pois D N * (h.branch hd N).total) 1 :=
  (pois_total D).congr_fun fun N ↦ by
    rw [show (h.branch hd N).total = 1 from (h.balance hd N).total, mul_one]

/-- The law of the ordinary pair after exact reweighting and Poisson averaging. -/
@[expose] def next (h : PriorPair μ) (hd : 0 < d) (hD : 0 ≤ D) :=
  WeightedSample.mixLaw (h.branch hd) (pois_nonneg hD) (h.sum_one hd D)

theorem mean_next (hd : 0 < d) (hD : 0 ≤ D) {f : Observation → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    mean (h.next hd hD) f = update μ d D f :=
  WeightedSample.mean_mix (h.branch hd) (pois_nonneg hD) (h.sum_one hd D) hf hb

theorem continuous_next (hd : 0 < d) (hD : 0 ≤ D) {f : Observation → ℝ}
    (hf : Continuous f) : mean (h.next hd hD) f = update μ d D f := by
  obtain ⟨_, _, hb⟩ := bounded hf
  exact h.mean_next hd hD hf.measurable hb

theorem approximation (hd : 0 < d) (hD : 0 ≤ D) :
    Tendsto (fun n ↦ experiment (advance ((grid n).signal μ h.prior h.aligned) hd hD n))
      atTop (𝓝 (h.next hd hD)) := by
  refine weak_of_continuous fun f hf ↦ ?_
  rw [h.continuous_next hd hD hf]
  exact advance_limit hd hD h.approximate h.prior tendsto_id hf

theorem consistent (hd : 0 < d) (hD : 0 ≤ D) :
    Calibrated (h.next hd hD) :=
  calibrated_limit (h.approximation hd hD) fun _ ↦ experiment_calibrated _

end PriorPair

theorem OrdinaryTreeLaw.step {P : ProbabilityMeasure BitProb}
    {ν : ℕ → ProbabilityMeasure Observation} (h : OrdinaryTreeLaw d D P ν)
    (hd : 0 < d) (hD : 0 ≤ D) (r : ℕ) :
    ν (r + 1) = (PriorPair.mk (h.proper r) (h.consistent r)).next hd hD := by
  refine measure_eq fun f _ hf ↦ ?_
  rw [h.recursion _ _ hf.continuous, PriorPair.continuous_next _ _ _ hf.continuous]

end

end

end Papers.arxiv_2611_05981.Weak
