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

public import Papers.arxiv_2611_05981.PlantedRecCount

/-!
# Reweighting the entire observed subtree at a new root
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Ordinary TreeUpdate Comparison

namespace Pinned

variable (T : Pinned) (μ : ProbabilityMeasure T.Sample) (d : ℕ)

/-- Push the law on formulas with revealed boundaries onto the root probability. -/
@[expose] def observed := μ.map T.read

/-- Retain each child marginal and each incident literal sign. -/
@[expose] def summarize {d N : ℕ} (z : Star T.Sample d N) : Star BitProb d N :=
  (T.read ∘ z.1, z.2)

theorem map_children (n : ℕ) :
    (replicas (Fin n) (T.observed μ) : Measure (Fin n → BitProb)) =
      Measure.map (fun x : Fin n → T.Sample ↦ T.read ∘ x)
        (replicas (Fin n) μ : Measure (Fin n → T.Sample)) :=
  (Measure.pi_map_pi (X := fun _ : Fin n ↦ T.Sample) (Y := fun _ ↦ BitProb)
    (μ := fun _ ↦ (μ : Measure T.Sample)) (f := fun _ ↦ T.read)
    (fun _ ↦ (measurable_of_countable _).aemeasurable)).symm

theorem summary_map (N : ℕ) :
    (starLaw (T.observed μ) d N : Measure (Star BitProb d N)) =
      Measure.map T.summarize (starLaw μ d N : Measure (Star T.Sample d N)) := by
  let r := (pack (iid (literals d) N) id : Measure (Fin N → Signs d))
  change (replicas (Fin (N * d)) (T.observed μ) : Measure (Fin (N * d) → BitProb)).prod r = _
  rw [T.map_children μ, show r = r.map id from Measure.map_id.symm]
  exact Measure.map_prod_map _ r (measurable_of_countable _) measurable_id

theorem summary_mean (N : ℕ) {f : Star BitProb d N → ℝ} (hf : Measurable f) :
    mean (starLaw μ d N) (fun z ↦ f (T.summarize z)) =
      mean (starLaw (T.observed μ) d N) f := by
  rw [mean, mean, T.summary_map μ]
  exact (integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable).symm

variable (L : ℝ)

/-- The auxiliary tree law tilted by the probability of satisfying the star. -/
@[expose] def branch (N : ℕ) : WeightedSample (layer T d).Sample where
  Space := Star T.Sample d N
  law := starLaw μ d N
  density z := Weak.likelihood L (T.summarize z)
  pos _ := likelihood_pos L _
  measurable := measurable_of_countable _
  finite := int_of_bound _ (measurable_of_countable _) (fun z ↦
    (abs_of_nonneg (likelihood_pos L (T.summarize z))).le.trans (likelihood_le L _))
  read z := ⟨N, z⟩
  observable := measurable_of_countable _

theorem branch_total :
    HasSum (fun N ↦ pois (rate d L) N * (T.branch μ d L N).total) 1 := by
  refine (plant_total (T.observed μ) d L).congr_fun fun N ↦ ?_
  exact congrArg (pois (rate d L) N * ·) (T.summary_mean μ d N
    (likelihood_continuous L).measurable)

variable {L}

/-- Formula and boundary law after one more level of clauses. -/
@[expose] def liftLaw (hl : 0 ≤ L) :=
  WeightedSample.mixLaw (T.branch μ d L) (pois_nonneg (rate_nonneg d hl))
    (T.branch_total μ d L)

theorem observed_lift (hl : 0 ≤ L) :
    (layer T d).observed (T.liftLaw μ d hl) = planted (T.observed μ) d hl := by
  refine measure_eq fun f _ hf ↦ ?_
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hf.continuous.abs.continuousOn
  have hb (p) : |f p| ≤ |f x| := hx (Set.mem_univ _)
  have hm := hf.continuous.measurable
  rw [observed, mean_map _ (measurable_of_countable _) hm, liftLaw,
    WeightedSample.mean_mix _ _ _ (measurable_of_countable _) (fun _ ↦ hb _),
    planted, WeightedSample.mean_mix _ _ _ hm hb]
  refine tsum_congr fun n ↦ congrArg (pois (rate d L) n * ·) ?_
  exact T.summary_mean μ d n (f := fun z ↦ Weak.likelihood L z * f (Weak.ratio value z))
    ((likelihood_continuous L).measurable.mul (hm.comp (ratio_measurable value_continuous)))

end Pinned

end

end

end Papers.arxiv_2611_05981.PlantedRec
