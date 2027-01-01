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


public import Papers.arxiv_2611_05981.TreeGibbsUnique
public import Papers.arxiv_2611_05981.WeakThreshold

/-!
# Lemma 6.2 for the Gibbs measure on the Poisson tree

We restate Lemma 6.2 with the pair of Definition 6.1 in place of the solution of the recursion,
and transfer the two bounds of Lemmas 6.6 and 6.7. With `d = k - 1` the clause mean is
`k α = (d + 1) α`.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Filter MeasureTheory PoissonTree Weak
open GraphLaw LocalLaw Ordinary Comparison Square SoftField
open scoped NNReal Topology

variable {d : ℕ} {α : ℝ}

/-- Mean number of child clauses of a variable, `k α` with `k = d + 1`. -/
@[expose] def clauseMean (d : ℕ) (α : ℝ) : ℝ≥0 := Real.toNNReal (((d : ℝ) + 1) * α)

theorem mean_coe (h : 0 ≤ α) : (clauseMean d α : ℝ) = ((d : ℝ) + 1) * α :=
  Real.coe_toNNReal _ (mul_nonneg (by positivity) h)

/-- The limiting pair law is the law of the root marginal and the boundary-conditioned root
marginal for the Gibbs measure on the depth-`r` ordinary Poisson tree. -/
theorem pair_gibbs (h : Regime d α) (r : ℕ) :
    pairLaw h r = gibbsPair d (clauseMean d α) (marginalLaw h) r := by
  refine recursion_gibbs h.dpos (regularity h).interior ?_ r
  rw [mean_coe h.nonneg]
  exact ordinary_tree h

/-- Stationarity in Lemma 6.2(ii): the root marginal of the weighted tree has law `P`. -/
theorem root_stationary (h : Regime d α) (r : ℕ) :
    (experiment d (clauseMean d α) (marginalLaw h)).map (rootMarginal r) =
      (marginalLaw h : Measure BitProb) := by
  rw [← first_gibbs, ← pair_gibbs, prior_law]

/-- Lemma 6.2 for the Gibbs measure of Definition 6.1. The partition function is almost surely
positive, the root marginal `p_{r,P}` has law `P` at every depth, and the pair of root marginals
of the random formula converges weakly to the law of `(p_{r,P}, Q_{r,P})`. -/
theorem gibbs_convergence :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ countDensity (d + 1) →
      ∃ P : ProbabilityMeasure BitProb,
        (∀ U ∈ 𝓝 P, Tendsto (outside d U) (density α) (𝓝 0)) ∧ InteriorBound P 4 ∧
        ∀ r, (∀ᵐ s ∂experiment d (clauseMean d α) P, 0 < partition s.1 s.2 r) ∧
          (experiment d (clauseMean d α) P).map (rootMarginal r) = (P : Measure BitProb) ∧
          Tendsto (graphPair d r) (density α) (𝓝 (gibbsPair d (clauseMean d α) P r)) := by
  filter_upwards [regime_eventual] with d hd α hα htop
  have h := hd α hα htop
  have he := regularity h
  refine ⟨marginalLaw h, fun _ hU ↦ empirical_limit h hU,
    ⟨he.interior, he.finite, he.bound.trans (by norm_num)⟩, fun r ↦
      ⟨(weights_ae he.interior).mono fun s hs ↦ partition_pos h.dpos _ _ hs r,
        root_stationary h r, ?_⟩⟩
  rw [← pair_gibbs h r]
  exact graph_limit h r

/-- Lemma 6.6 for the Gibbs measure on the tree: a lower bound for `E[Q (1 - Q)]` at every depth
beyond a common one. -/
theorem gibbs_variance :
    ∀ᶠ d : ℕ in atTop,
      (level (d + 1) : ℝ) ≤ (2 * (depthConstant + 1) + 3) *
        Real.log (Real.log (d + 1 : ℕ)) ^ (1 / 16 : ℝ) ∧
      ∀ α : ℝ, ∀ h : Regime d α, 0 < α → α ≤ Connectivity.endpoint (d + 1) →
        ∀ s, seed (d + 1) ≤ mean (gibbsPair d (clauseMean d α) (marginalLaw h)
          (level (d + 1) + s)) (fun x ↦ post x * (1 - post x)) := by
  filter_upwards [depth_variance] with d hd
  refine ⟨hd.1, fun α h hα hu s ↦ ?_⟩
  rw [← pair_gibbs h]
  exact hd.2 α h hα hu s

/-- Lemma 6.7 for the Gibbs measure on the tree: an upper bound for `E[min(Q, 1 - Q)]`. -/
theorem gibbs_prediction {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, ∀ h : Regime d α, α ≤ countDensity (d + 1) →
      Reconstruction.center (d + 1) + ε ≤ intensity d α →
      ∀ r, mean (gibbsPair d (clauseMean d α) (marginalLaw h) r)
        (fun x ↦ min (post x) (1 - post x)) ≤ 1 / (2 * (d * intensity d α)) := by
  filter_upwards [prediction_error he] with d hd α h hu hl r
  rw [← pair_gibbs h]
  exact hd α h hu hl r

end

end

end Papers.arxiv_2611_05981.TreeGibbs
