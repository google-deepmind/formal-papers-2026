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

public import Papers.arxiv_2611_05981.WeakGraph
public import Papers.arxiv_2611_05981.WeakEnvelope

/-!
# A common limit for the graph and finite tree experiments
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary GraphLaw LocalLaw

variable {d : ℕ} {α : ℝ}

theorem shared (h : Regime d α) (r : ℕ) :
    ∃ μ, Tendsto (graphPair d r) (density α) (𝓝 μ) ∧
      Tendsto (fun j ↦ experiment (model h r j)) treeFilter (𝓝 μ) := by
  have := density_live h.nonneg
  have := tree_live
  exact (graph_link h r).limit

/-- Deterministic distribution of the limiting prior and posterior at depth `r`. -/
@[expose] def pairLaw (h : Regime d α) (r : ℕ) : ProbabilityMeasure Observation :=
  (shared h r).choose

/-- The deterministic limiting law of the root marginal. -/
@[expose] def marginalLaw (h : Regime d α) := firstLaw (pairLaw h 0)

theorem graph_limit (h : Regime d α) (r : ℕ) :
    Tendsto (graphPair d r) (density α) (𝓝 (pairLaw h r)) := (shared h r).choose_spec.1

theorem tree_limit (h : Regime d α) (r : ℕ) :
    Tendsto (fun j ↦ experiment (model h r j)) treeFilter (𝓝 (pairLaw h r)) :=
  (shared h r).choose_spec.2

theorem prior_law (h : Regime d α) (r : ℕ) :
    firstLaw (pairLaw h r) = marginalLaw h := by
  have := density_live h.nonneg
  refine tendsto_nhds_unique (first_limit (graph_limit h r)) ?_
  exact (first_limit (graph_limit h 0)).congr'
    (Eventually.of_forall fun i ↦ (graph_first d r i).symm)

theorem regularity (h : Regime d α) : InteriorBound (marginalLaw h) (7 / 2) := by
  have := tree_live
  exact envelope_limit (tree_limit h 0) (by norm_num) fun j ↦
    h.window.boundary_envelope h.dpos j.2 j.1 0

theorem calibrated (h : Regime d α) (r : ℕ) : Calibrated (pairLaw h r) := by
  have := tree_live
  exact calibrated_limit (tree_limit h r) fun j ↦ experiment_calibrated _

/-- Test a bit probability and the fully revealed bit. -/
@[expose] def bernoulli (f : Observation → ℝ) (p : BitProb) :=
  (p : ℝ) * f (p, 1) + (1 - (p : ℝ)) * f (p, 0)

theorem continuous_bernoulli {f : Observation → ℝ} (hf : Continuous f) :
    Continuous (bernoulli f) := by
  unfold bernoulli
  fun_prop

theorem reveal_mean (X : Signal) (f : Observation → ℝ) :
    mean (experiment (reveal X)) f =
      mean (experiment (reveal X)) (fun x ↦ bernoulli f x.1) := by
  rw [mean_unpack, mean_unpack, reveal_test, reveal_test]
  refine E_congr fun a _ ↦ ?_
  have ho : clamp 1 = 1 := clamp_val (1 : BitProb)
  have hz : clamp 0 = 0 := clamp_val (0 : BitProb)
  simp only [unpack, bernoulli, ho, hz, clamp_mem (X.closed a)]
  ring

theorem depth_zero (h : Regime d α) {f : Observation → ℝ} (hf : Continuous f) :
    mean (pairLaw h 0) f = mean (marginalLaw h) (bernoulli f) := by
  have := tree_live
  rw [marginalLaw, mean_first _ (continuous_bernoulli hf).measurable]
  refine tendsto_nhds_unique (mean_tendsto (tree_limit h 0) hf) ?_
  refine (mean_tendsto (tree_limit h 0)
    ((continuous_bernoulli hf).comp continuous_fst)).congr' (Eventually.of_forall fun j ↦ ?_)
  rw [model, boundary, tree]
  exact (reveal_mean _ f).symm


end

end

end Papers.arxiv_2611_05981.Weak
