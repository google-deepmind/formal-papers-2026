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

public import Papers.arxiv_2611_05981.WeakPlanted
public import Papers.arxiv_2611_05981.WeakPoisson

/-!
# Continuity of the planted update, including degenerate posteriors
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary Comparison

variable {d N : ℕ} {L C : ℝ} {f : BitProb → ℝ}

/-- Weighted test at the root after accepting a proposed ordinary star. -/
@[expose] def plantedScore (L : ℝ) (f : BitProb → ℝ) (z : Star BitProb d N) :=
  likelihood L z * f (ratio value z)

theorem score_bound (hb : ∀ x, |f x| ≤ C) (z : Star BitProb d N) :
    |plantedScore L f z| ≤ exp L * C := by
  rw [plantedScore, abs_mul, abs_of_nonneg (likelihood_pos L z)]
  exact mul_le_mul (likelihood_le L z) (hb _) (abs_nonneg _) (exp_pos _).le

theorem continuous_plantedScore (L : ℝ) (hf : Continuous f) :
    Continuous (plantedScore (d := d) (N := N) L f) := by
  obtain ⟨C, _, hb⟩ := bounded hf
  refine continuous_vanishing (likelihood_continuous L) (C := C) (fun _ ↦ hb _) fun z hz ↦ ?_
  exact hf.continuousAt.comp (ratio_continuous value_continuous
    (fun he ↦ hz (by rw [likelihood, he, mul_zero])))

theorem mean_series (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L)
    (hf : Continuous f) : mean (planted μ d hL) f =
    ∑' N, pois (rate d L) N * mean (starLaw μ d N) (plantedScore L f) := by
  obtain ⟨_, _, hb⟩ := bounded hf
  exact WeightedSample.mean_mix (plantBranch μ d L) (pois_nonneg (rate_nonneg d hL))
    (plant_total μ d L) hf.measurable hb

theorem plant_limit {I : Type} {l : Filter I} {ν : I → ProbabilityMeasure BitProb}
    {μ : ProbabilityMeasure BitProb} (h : Tendsto ν l (𝓝 μ)) (d : ℕ) (hL : 0 ≤ L) :
    Tendsto (fun i ↦ planted (ν i) d hL) l (𝓝 (planted μ d hL)) := by
  refine weak_of_continuous fun φ hf ↦ ?_
  obtain ⟨_, _, hb⟩ := bounded hf
  simp only [mean_series _ _ _ hf]
  exact poisson_limit (rate_nonneg _ hL)
    (fun _ _ ↦ mean_abs _ (score_bound hb))
    (fun N ↦ star_limit h d N _ (continuous_plantedScore L hf))

theorem finite_plant {A : Type} [Fintype A] (p : CoreLaw.Dist A) (v : A → BitProb)
    (d : ℕ) (hL : 0 ≤ L) (hf : Continuous f) :
    mean (planted (pack p v) d hL) f = plant p (value ∘ v) d L (f ∘ clamp) := by
  rw [mean_series _ _ _ hf, plant]
  refine tsum_congr fun N ↦ congrArg (pois (rate d L) N * ·) ?_
  rw [star_flat, plantAt]
  simp only [plantedScore, likelihood, mass_flat, ratio_flat]
  rfl

end

end

end Papers.arxiv_2611_05981.Weak
