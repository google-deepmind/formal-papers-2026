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

public import Papers.arxiv_2611_05981.WeakSecond

/-!
# Weak convergence in probability of the empirical distribution
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open GraphLaw Augmentation
open scoped NNReal

/-- A test and a strictly positive tolerance. -/
structure Criterion where
  /-- Continuous statistic of a bit probability. -/
  test : BitProb → ℝ
  /-- Lipschitz bound for the statistic. -/
  constant : ℝ≥0
  lip : LipschitzWith constant test
  /-- The size of the deviation to detect. -/
  radius : ℝ
  pos : 0 < radius

/-- Test error in units of the prescribed tolerance. -/
@[expose] def deviation (μ ν : ProbabilityMeasure BitProb) (c : Criterion) :=
  c.radius⁻¹ * |mean ν c.test - mean μ c.test|

theorem deviation_nonneg (μ ν : ProbabilityMeasure BitProb) (c : Criterion) :
    0 ≤ deviation μ ν c := mul_nonneg (inv_nonneg.mpr c.pos.le) (abs_nonneg _)

theorem detect (μ ν : ProbabilityMeasure BitProb) (hne : ν ≠ μ) :
    ∃ c, 1 < deviation μ ν c := by
  by_contra! he
  refine hne (measure_eq fun f K hf ↦ ?_)
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  let c : Criterion := ⟨f, K, hf, _, half_pos hp⟩
  have hh := (inv_mul_le_iff₀ c.pos).mp (he c)
  change |mean ν f - mean μ f| ≤ |mean ν f - mean μ f| / 2 * 1 at hh
  linarith

theorem finite_tests {μ : ProbabilityMeasure BitProb} {U : Set (ProbabilityMeasure BitProb)}
    (hU : U ∈ 𝓝 μ) :
    ∃ s : Finset Criterion, ∀ ν ∉ U, 1 ≤ ∑ c ∈ s, deviation μ ν c := by
  classical
  obtain ⟨V, hVU, ho, hv⟩ := mem_nhds_iff.mp hU
  let W (c : Criterion) := {ν | 1 < deviation μ ν c}
  have hop (c : Criterion) : IsOpen (W c) :=
    isOpen_lt continuous_const (continuous_const.mul
      (((continuous_mean c.lip.continuous).sub continuous_const).abs))
  have hcover : Vᶜ ⊆ ⋃ c, W c := fun ν hn ↦ Set.mem_iUnion.mpr
    (detect μ ν fun he ↦ hn (he.symm ▸ hv))
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover W hop hcover
  refine ⟨s, fun ν hn ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := Set.mem_iUnion₂.mp (hs (show ν ∈ Vᶜ from fun h ↦ hn (hVU h)))
  exact (show 1 < deviation μ ν c from he).le.trans
    (Finset.single_le_sum (fun t _ ↦ deviation_nonneg μ ν t) hc)

variable {d : ℕ} {α : ℝ}

theorem expected_deviation (h : Regime d α) (c : Criterion) :
    Tendsto (fun i ↦ random d i fun F ↦
      deviation (marginalLaw h) (empiricalLaw (positive d i.1) F) c)
        (density α) (𝓝 0) := by
  simp only [deviation, random, E_mul]
  simpa only [mul_zero, random] using (absolute_moment h c.lip).const_mul c.radius⁻¹

/-- Probability of missing a weak neighborhood of the limiting measure. -/
@[expose] def outside (d : ℕ) (U : Set (ProbabilityMeasure BitProb)) (i : Index) :=
  (formulaLaw (fits d i.1) i.2).pr fun y ↦ empiricalLaw (positive d i.1) (bag y) ∉ U

theorem empirical_limit (h : Regime d α) {U : Set (ProbabilityMeasure BitProb)}
    (hU : U ∈ 𝓝 (marginalLaw h)) : Tendsto (outside d U) (density α) (𝓝 0) := by
  classical
  obtain ⟨s, hs⟩ := finite_tests hU
  have ht := tendsto_finsetSum s (fun c _ ↦ expected_deviation h c)
  rw [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [outside, ← E_indicator]
    exact E_nonneg fun _ _ ↦ by split <;> norm_num
  simp only [outside, ← E_indicator, random, ← E_sum]
  refine E_mono fun y _ ↦ ?_
  split
  · exact hs _ (by assumption)
  exact Finset.sum_nonneg fun _ _ ↦ deviation_nonneg _ _ _


end

end

end Papers.arxiv_2611_05981.Weak
