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

public import Papers.arxiv_2611_05981.WeakStep
public import Papers.arxiv_2611_05981.UpdateSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Removing the degree cutoff from the ordinary recursion
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary Comparison GraphLaw LocalLaw

variable {d : ℕ} {D α C : ℝ} {μ : ProbabilityMeasure Observation}
  {I : Type} {l : Filter I} {f : Observation → ℝ} {Y : I → Signal}

/-- Expectation under the exact ordinary one-step law of Definition 6.3. -/
@[expose] def update (μ : ProbabilityMeasure Observation) (d : ℕ) (D : ℝ)
    (f : Observation → ℝ) := ∑' N, pois D N * ordinaryAt μ d N f

theorem poisson_limit (hD : 0 ≤ D) {u : I → ℕ → ℝ} {v : ℕ → ℝ}
    (hu : ∀ i N, |u i N| ≤ C) (ht : ∀ N, Tendsto (fun i ↦ u i N) l (𝓝 (v N))) :
    Tendsto (fun i ↦ ∑' N, pois D N * u i N) l (𝓝 (∑' N, pois D N * v N)) := by
  refine tendsto_tsum_of_dominated_convergence ((pois_total D).summable.mul_right C)
    (fun N ↦ (ht N).const_mul _) (Eventually.of_forall fun i N ↦ ?_)
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (pois_nonneg hD N)]
  exact mul_le_mul_of_nonneg_left (hu i N) (pois_nonneg hD N)

theorem bounded_step (Y : Signal) (hd : 0 < d) (N : ℕ) (hb : ∀ x, |f x| ≤ C) :
    |(step Y hd N).test (unpack f)| ≤ C :=
  (abs_E _ _).trans (E_le fun _ _ ↦ hb _)

theorem ordinary_limit [l.NeBot] (hd : 0 < d) (hD : 0 ≤ D)
    (h : Tendsto (fun i ↦ experiment (Y i)) l (𝓝 μ))
    (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1)
    (hf : Continuous f) :
    Tendsto (fun i ↦ ordinary (Y i) hd D (unpack f)) l (𝓝 (update μ d D f)) := by
  obtain ⟨_, _, hb⟩ := bounded hf
  exact poisson_limit hD (fun i N ↦ bounded_step (Y i) hd N hb) (fun N ↦ step_limit hd N h hp hf)

theorem advance_limit [l.NeBot] (hd : 0 < d) (hD : 0 ≤ D)
    (h : Tendsto (fun i ↦ experiment (Y i)) l (𝓝 μ))
    (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1)
    {K : I → ℕ} (hK : Tendsto K l atTop) (hf : Continuous f) :
    Tendsto (fun i ↦ mean (experiment (advance (Y i) hd hD (K i))) f) l (𝓝 (update μ d D f)) := by
  obtain ⟨C, _, hb⟩ := bounded hf
  have he := (((tail_zero D).comp hK).const_mul 2).mul_const C
  rw [mul_zero, zero_mul] at he
  refine close_tendsto (ordinary_limit hd hD h hp hf) he fun i ↦ ?_
  rw [mean_unpack, advance_test]
  exact poisson_cut hD (ordinary_sum (Y i) hd hD (fun _ _ _ _ ↦ hb _))
    (fun N ↦ bounded_step (Y i) hd N hb) (K i)

theorem interior_prior {C : ℝ} (h : InteriorBound (firstLaw μ) C) :
    ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_of_ae_map measurable_fst.aemeasurable (p := fun p : BitProb ↦
    (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) h.interior

theorem pair_interior (h : Regime d α) (r : ℕ) :
    ∀ᵐ x ∂(pairLaw h r : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1 :=
  interior_prior (by rw [prior_law]; exact regularity h : InteriorBound _ (7 / 2))

theorem evolution (h : Regime d α) (r : ℕ) (hf : Continuous f) :
    mean (pairLaw h (r + 1)) f = update (pairLaw h r) d ((d + 1) * α) f := by
  have := tree_live
  have hk : Tendsto Prod.snd treeFilter atTop := tendsto_snd.mono_left curry_le_prod
  refine tendsto_nhds_unique (mean_tendsto (tree_limit h (r + 1)) hf) ?_
  exact (advance_limit h.dpos h.window.rate (tree_limit h r) (pair_interior h r) hk hf).congr'
    (Eventually.of_forall fun j ↦ by simp only [model_succ])

end

end

end Papers.arxiv_2611_05981.Weak
