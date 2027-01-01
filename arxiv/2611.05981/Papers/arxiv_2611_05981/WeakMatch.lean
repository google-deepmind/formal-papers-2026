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

public import Papers.arxiv_2611_05981.WeakFinite
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith

/-!
# Identifying weak limits from an ordered family of approximations
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open scoped NNReal

variable {X I J : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ ν : ProbabilityMeasure X} {l : Filter I} {m : Filter J}
  {p : I → ProbabilityMeasure X} {q : J → ProbabilityMeasure X}

omit [CompactSpace X] in
theorem measure_eq
    (h : ∀ f : X → ℝ, ∀ {K : ℝ≥0}, LipschitzWith K f → mean μ f = mean ν f) :
    μ = ν := by
  have he : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
    rintro f _ ⟨K, hf⟩
    change Tendsto (fun _ : ℕ ↦ mean μ f) _ (𝓝 (mean ν f))
    rw [h f hf]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds he

theorem cluster [l.NeBot] (p : I → ProbabilityMeasure X) :
    ∃ μ, MapClusterPt μ l p :=
  exists_clusterPt_of_compactSpace (l.map p)

theorem cluster_close (h : MapClusterPt μ l p) {f : X → ℝ} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) : ∃ᶠ i in l, |mean (p i) f - mean μ f| < ε := by
  refine h.frequently (p := fun ν ↦ |mean ν f - mean μ f| < ε) ?_
  have h' := ((continuous_mean hf).continuousAt (x := μ)).tendsto
  simpa only [Metric.mem_ball, Real.dist_eq] using h'.eventually (Metric.ball_mem_nhds _ he)

/-- First take i to its limit with j fixed, then improve the approximation j. -/
@[expose] def Linked (l : Filter I) (m : Filter J) (p : I → ProbabilityMeasure X)
    (q : J → ProbabilityMeasure X) :=
  ∀ f : X → ℝ, ∀ {K : ℝ≥0}, LipschitzWith K f → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in m, ∀ᶠ i in l, |mean (p i) f - mean (q j) f| < ε

theorem Linked.eq (h : Linked l m p q) (hp : MapClusterPt μ l p) (hq : MapClusterPt ν m q) :
    μ = ν := by
  refine measure_eq fun f _ hf ↦ ?_
  by_contra he
  let ε := |mean μ f - mean ν f| / 3
  have he' : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
  obtain ⟨j, hj, hj'⟩ := ((cluster_close hq hf.continuous he').and_eventually
    (h f hf ε he')).exists
  obtain ⟨i, hi, hi'⟩ := ((cluster_close hp hf.continuous he').and_eventually hj').exists
  have h₁ := abs_sub_le (mean μ f) (mean (p i) f) (mean ν f)
  have h₂ := abs_sub_le (mean (p i) f) (mean (q j) f) (mean ν f)
  rw [abs_sub_comm (mean μ f) (mean (p i) f)] at h₁
  unfold ε at hj hi hi'
  linarith only [h₁, h₂, hi, hi', hj]

theorem Linked.limit [l.NeBot] [m.NeBot] (h : Linked l m p q) :
    ∃ μ, Tendsto p l (𝓝 μ) ∧ Tendsto q m (𝓝 μ) := by
  obtain ⟨μ, hp⟩ := cluster (l := l) p
  obtain ⟨ν, hq⟩ := cluster (l := m) q
  obtain rfl := h.eq hp hq
  exact ⟨μ, tendsto_nhds_of_unique_mapClusterPt fun _ hx ↦ h.eq hx hq,
    tendsto_nhds_of_unique_mapClusterPt fun _ hx ↦ (h.eq hp hx).symm⟩

theorem weak_of_continuous
    (h : ∀ f : X → ℝ, Continuous f → Tendsto (fun i ↦ mean (p i) f) l (𝓝 (mean μ f))) :
    Tendsto p l (𝓝 μ) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ measure_eq fun f _ hf ↦ ?_
  by_contra he
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  have hm := (Metric.tendsto_nhds.mp (h f hf.continuous)) _ (half_pos hp)
  obtain ⟨i, hi, hu⟩ := ((cluster_close hν hf.continuous (half_pos hp)).and_eventually hm).exists
  rw [Real.dist_eq] at hu
  rw [abs_sub_comm] at hi
  linarith only [hi, hu, abs_sub_le (mean ν f) (mean (p i) f) (mean μ f)]

end

end

end Papers.arxiv_2611_05981.Weak
