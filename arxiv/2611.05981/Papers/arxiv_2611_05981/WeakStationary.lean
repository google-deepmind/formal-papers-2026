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

public import Papers.arxiv_2611_05981.WeakConcentration
public import Papers.arxiv_2611_05981.WeakPoisson

/-!
# Stationarity and the empirical local law of Lemma 6.2
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary GraphLaw LocalLaw

variable {d : ℕ} {D α : ℝ} {P : ProbabilityMeasure BitProb}
  {ν ξ : ℕ → ProbabilityMeasure Observation}

/-- The distributional recursion on the ordinary tree with independent boundary
priors of law `P`. At depth zero the boundary reveals the realized bit. Each
step samples independent copies of the child pair for every literal and uses
the exact ratio of normalizers from Definition 6.3. -/
structure OrdinaryTreeLaw (d : ℕ) (D : ℝ) (P : ProbabilityMeasure BitProb)
    (ν : ℕ → ProbabilityMeasure Observation) : Prop where
  boundary : ∀ f : Observation → ℝ, Continuous f → mean (ν 0) f = mean P (bernoulli f)
  recursion : ∀ r, ∀ f : Observation → ℝ, Continuous f →
    mean (ν (r + 1)) f = update (ν r) d D f
  proper : ∀ r, ∀ᵐ x ∂(ν r : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1
  consistent : ∀ r, Calibrated (ν r)
  normalized : ∀ r N, Balance (starLaw (ν r) d N) (mass pre) (mass post)

theorem OrdinaryTreeLaw.unique (h : OrdinaryTreeLaw d D P ν)
    (h' : OrdinaryTreeLaw d D P ξ) : ν = ξ := by
  funext r
  induction r with
  | zero =>
    exact measure_eq fun f _ hf ↦
      (h.boundary f hf.continuous).trans (h'.boundary f hf.continuous).symm
  | succ r ih =>
    refine measure_eq fun f _ hf ↦ ?_
    rw [h.recursion r f hf.continuous, h'.recursion r f hf.continuous, ih]

theorem OrdinaryTreeLaw.total (h : OrdinaryTreeLaw d D P ν) (r N : ℕ) :
    mean (starLaw (ν r) d N) (fun z ↦ mass post z / mass pre z) = 1 :=
  (h.normalized r N).total

theorem ordinary_tree (h : Regime d α) :
    OrdinaryTreeLaw d ((d + 1) * α) (marginalLaw h) (pairLaw h) := by
  have := tree_live
  exact ⟨fun _ hf ↦ depth_zero h hf, fun r _ hf ↦ evolution h r hf, pair_interior h,
    calibrated h, fun r N ↦ star_balance h.dpos N (tree_limit h r) (pair_interior h r)⟩

/-- Lemma 6.2. Convergence in probability in the weak topology, the inverse
bias estimate and convergence in law of the two root marginals at every radius.
The first marginal of the ordinary tree law is independent of the radius. -/
theorem local_weak_convergence :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ countDensity (d + 1) →
      ∃ P : ProbabilityMeasure BitProb, ∃ ν : ℕ → ProbabilityMeasure Observation,
        (∀ U ∈ 𝓝 P, Tendsto (outside d U) (density α) (𝓝 0)) ∧
        InteriorBound P 4 ∧ OrdinaryTreeLaw d ((d + 1) * α) P ν ∧
        ∀ r, firstLaw (ν r) = P ∧ Tendsto (graphPair d r) (density α) (𝓝 (ν r)) := by
  filter_upwards [regime_eventual] with d hd α hα htop
  have h := hd α hα htop
  have he := regularity h
  exact ⟨marginalLaw h, pairLaw h, fun _ hU ↦ empirical_limit h hU,
    ⟨he.interior, he.finite, he.bound.trans (by norm_num)⟩, ordinary_tree h,
    fun r ↦ ⟨prior_law h r, graph_limit h r⟩⟩

end

end

end Papers.arxiv_2611_05981.Weak
