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

public import Papers.arxiv_2611_05981.WeakProduct
public import Papers.arxiv_2611_05981.OrdinaryTree

/-!
# Weak limits of calibrated prior and posterior pairs
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary

/-- The compact space of bit probabilities. -/
abbrev BitProb := Set.Icc (0 : ℝ) 1

/-- A prior followed by a posterior. -/
abbrev Observation := BitProb × BitProb

/-- Projection onto the space of bit probabilities. -/
@[expose] def clamp (x : ℝ) : BitProb :=
  ⟨min 1 (max 0 x), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem continuous_clamp : Continuous clamp :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _

theorem clamp_val (x : BitProb) : clamp x = x := by
  ext
  exact (congrArg (min 1) (max_eq_right x.property.1)).trans (min_eq_right x.property.2)

theorem clamp_mem {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : (clamp x : ℝ) = x :=
  (congrArg (min 1) (max_eq_right h.1)).trans (min_eq_right h.2)

/-- Real-valued first coordinate. -/
@[expose] def pre (x : Observation) := (x.1 : ℝ)

/-- Real-valued second coordinate. -/
@[expose] def post (x : Observation) := (x.2 : ℝ)

theorem continuous_pre : Continuous pre := continuous_subtype_val.comp continuous_fst

theorem continuous_post : Continuous post := continuous_subtype_val.comp continuous_snd

/-- The observed pair at a finite sample point. -/
@[expose] def observe (X : Signal) (x : X.Sample) : Observation :=
  (⟨X.prior x, X.closed x⟩, ⟨X.post x, X.unit x⟩)

/-- The joint distribution of a finite experiment. -/
@[expose] def experiment (X : Signal) := pack X.law (observe X)

/-- The law of the prior alone. -/
@[expose] def firstLaw (μ : ProbabilityMeasure Observation) := μ.map Prod.fst

theorem mean_first (μ : ProbabilityMeasure Observation) {f : BitProb → ℝ}
    (hf : Measurable f) :
    mean (firstLaw μ) f = mean μ (fun x ↦ f x.1) := mean_map μ measurable_fst hf

theorem mean_experiment (X : Signal) (f : Observation → ℝ) :
    mean (experiment X) f = E X.law (fun x ↦ f (observe X x)) := mean_pack _ _ _

theorem experiment_test (X : Signal) (f : ℝ → ℝ → ℝ) :
    mean (experiment X) (fun x ↦ f (pre x) (post x)) = X.test f := mean_pack _ _ _

theorem first_experiment (X : Signal) :
    firstLaw (experiment X) = pack X.law (fun x ↦ (observe X x).1) := by
  refine measure_eq fun f _ hf ↦ ?_
  rw [mean_first _ hf.continuous.measurable, mean_experiment, mean_pack]

/-- Equality of the posterior's conditional mean and the prior when tested
against continuous functions of the prior. -/
@[expose] def Calibrated (μ : ProbabilityMeasure Observation) : Prop :=
  ∀ f : BitProb → ℝ, Continuous f →
    mean μ (fun x ↦ f x.1 * post x) = mean μ (fun x ↦ f x.1 * pre x)

theorem experiment_calibrated (X : Signal) : Calibrated (experiment X) := by
  intro f _
  rw [mean_experiment, mean_experiment]
  have hh := X.same (fun p ↦ f (clamp p))
  have hc (x : X.Sample) : clamp (X.prior x) = (observe X x).1 :=
    clamp_val (observe X x).1
  simp only [hc] at hh
  exact hh

variable {I : Type} {l : Filter I} {p : I → ProbabilityMeasure Observation}
  {μ : ProbabilityMeasure Observation}

theorem first_limit (h : Tendsto p l (𝓝 μ)) :
    Tendsto (fun i ↦ firstLaw (p i)) l (𝓝 (firstLaw μ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst

theorem calibrated_limit [l.NeBot] (h : Tendsto p l (𝓝 μ))
    (hc : ∀ i, Calibrated (p i)) : Calibrated μ := by
  intro f hf
  have ht := (hf.comp (continuous_fst (Y := BitProb)))
  refine tendsto_nhds_unique (mean_tendsto h (ht.mul continuous_post)) ?_
  exact (mean_tendsto h (ht.mul continuous_pre)).congr'
    (Eventually.of_forall fun i ↦ (hc i f hf).symm)

theorem continuous_test (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun x : Observation ↦ f (pre x) (post x)))
    {X : I → Signal} (h : Tendsto (fun i ↦ experiment (X i)) l (𝓝 μ)) :
    Tendsto (fun i ↦ (X i).test f) l (𝓝 (mean μ fun x ↦ f (pre x) (post x))) := by
  simpa only [experiment_test] using mean_tendsto h hf

end

end

end Papers.arxiv_2611_05981.Weak
