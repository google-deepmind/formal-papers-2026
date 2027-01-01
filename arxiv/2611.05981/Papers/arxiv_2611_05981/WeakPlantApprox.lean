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

public import Papers.arxiv_2611_05981.WeakOrdinary
public import Papers.arxiv_2611_05981.WeakPlantLimit
public import Papers.arxiv_2611_05981.UpdateDecay

/-!
# Approximation of the ordinary posterior by the planted update
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary Comparison

variable {d : ℕ} {L C : ℝ} {μ : ProbabilityMeasure Observation}
  {f : BitProb → ℝ}

/-- The posterior law of a joint experiment. -/
@[expose] def lastLaw (μ : ProbabilityMeasure Observation) := μ.map Prod.snd

theorem mean_last (μ : ProbabilityMeasure Observation) (hf : Measurable f) :
    mean (lastLaw μ) f = mean μ (fun x ↦ f x.2) := mean_map μ measurable_snd hf

theorem last_limit {I : Type} {l : Filter I} {ν : I → ProbabilityMeasure Observation}
    (h : Tendsto ν l (𝓝 μ)) : Tendsto (fun i ↦ lastLaw (ν i)) l (𝓝 (lastLaw μ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_snd

theorem last_pack {A : Type} [Fintype A] (p : CoreLaw.Dist A) (v : A → Observation) :
    lastLaw (pack p v) = pack p (fun x ↦ (v x).2) := by
  refine measure_eq fun g _ hg ↦ ?_
  rw [mean_last _ hg.continuous.measurable, mean_pack, mean_pack]

theorem first_pack {A : Type} [Fintype A] (p : CoreLaw.Dist A) (v : A → Observation) :
    firstLaw (pack p v) = pack p (fun x ↦ (v x).1) := by
  refine measure_eq fun g _ hg ↦ ?_
  rw [mean_first _ hg.continuous.measurable, mean_pack, mean_pack]

theorem plant_test (h : PriorPair μ) (hG : InteriorBound (firstLaw μ) 4)
    (hd : 0 < d) (ht : Tight d) (hL : L ∈ Set.Icc (0 : ℝ) (d + 1))
    (hf : Continuous f) (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    |mean (lastLaw (h.next hd (rate_nonneg d hL.1))) f -
      mean (planted (lastLaw μ) d hL.1) f| ≤ C * eta d := by
  have ho := ordinary_limit hd (rate_nonneg d hL.1) h.approximate h.prior
    (hf.comp continuous_snd)
  have hp := mean_tendsto (plant_limit (last_limit h.approximate) d hL.1) hf
  rw [mean_last _ hf.measurable, h.continuous_next _ _ (f := fun x ↦ f x.2)
    (hf.comp continuous_snd)]
  refine le_of_tendsto' (ho.sub hp).abs fun n ↦ ?_
  let X := (grid n).signal μ h.prior h.aligned
  have hc' : X.envelope ≤ 4 := (grid n).cost hG
  change |ordinary X hd (rate d L) (fun _ b ↦ f (clamp b)) -
    mean (planted (lastLaw (experiment X)) d hL.1) f| ≤ _
  rw [experiment, last_pack, finite_plant _ _ _ _ hf]
  exact ht.approx X hd hc' hL hc (fun _ _ ↦ hb _)

end

end

end Papers.arxiv_2611_05981.Weak
