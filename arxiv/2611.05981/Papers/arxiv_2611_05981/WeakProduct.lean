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

public import Papers.arxiv_2611_05981.WeakTensor
public import Papers.arxiv_2611_05981.WeakMatch
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Independent product measures and passage to weak limits
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Finset

variable {B X A I : Type} [Fintype B] [MeasurableSpace X] [Fintype A]

/-- Independent coordinates with common marginal μ. -/
@[expose] def replicas (B : Type) [Fintype B] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (B → X) :=
  ⟨Measure.pi (fun _ : B ↦ (μ : Measure X)), inferInstance⟩

theorem mean_prod (μ : ProbabilityMeasure X) (f : B → X → ℝ) :
    mean (replicas B μ) (fun x ↦ ∏ i, f i (x i)) = ∏ i, mean μ (f i) :=
  integral_fintype_prod_eq_prod f

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]
  {μ : ProbabilityMeasure X} {l : Filter I} {p : I → ProbabilityMeasure (B → X)}

theorem tensor_limit (h : ∀ f : B → X → ℝ, (∀ i, Continuous (f i)) →
    Tendsto (fun n ↦ mean (p n) (fun x ↦ ∏ i, f i (x i))) l (𝓝 (∏ i, mean μ (f i))))
    {g : (B → X) → ℝ} (hg : Tensor g) :
    Tendsto (fun n ↦ mean (p n) g) l (𝓝 (mean (replicas B μ) g)) := by
  induction hg with
  | const c => simp only [mean_const]; exact tendsto_const_nhds
  | prod f hf => rw [mean_prod]; exact h f hf
  | add hf hg a b =>
    simp only [mean_add _ hf.continuous hg.continuous]
    exact a.add b
  | scale c hf a =>
    simp only [mean_scale]
    exact a.const_mul c

theorem by_products (h : ∀ f : B → X → ℝ, (∀ i, Continuous (f i)) →
    Tendsto (fun n ↦ mean (p n) (fun x ↦ ∏ i, f i (x i))) l (𝓝 (∏ i, mean μ (f i)))) :
    Tendsto p l (𝓝 (replicas B μ)) := by
  refine weak_of_continuous fun f hf ↦ Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hu⟩ := tensor_approx hf hp
  filter_upwards [Metric.tendsto_nhds.mp (tensor_limit h hg) _ hp] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h₁ := abs_sub_le (mean (p i) f) (mean (p i) g) (mean (replicas B μ) f)
  have h₂ := abs_sub_le (mean (p i) g) (mean (replicas B μ) g) (mean (replicas B μ) f)
  have h₃ := mean_diff (p i) hg.continuous hf hu
  rw [abs_sub_comm] at h₃
  linarith only [hi, h₁, h₂, h₃, mean_diff (replicas B μ) hg.continuous hf hu]

theorem replicas_tendsto (B : Type) [Fintype B] {q : I → ProbabilityMeasure X}
    (h : Tendsto q l (𝓝 μ)) :
    Tendsto (fun i ↦ replicas B (q i)) l (𝓝 (replicas B μ)) := by
  refine by_products fun f hf ↦ ?_
  simp only [mean_prod]
  exact tendsto_finsetProd univ fun i _ ↦ mean_tendsto h (hf i)

theorem pack_replicas (p : CoreLaw.Dist A) (v : A → X) (n : ℕ) :
    pack (iid p n) (fun x ↦ v ∘ x) = replicas (Fin n) (pack p v) := by
  have he : Tendsto (fun _ : ℕ ↦ pack (iid p n) (fun x ↦ v ∘ x)) atTop
      (𝓝 (replicas (Fin n) (pack p v))) := by
    refine by_products fun f _ ↦ ?_
    simp only [mean_pack, Function.comp_apply]
    have h := E_draw_product (fun _ : Fin n ↦ p) (fun i a ↦ f i (v a))
    rw [← h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds he

theorem replicas_pack_mean (p : CoreLaw.Dist A) (v : A → X) (n : ℕ)
    (g : (Fin n → X) → ℝ) :
    mean (replicas (Fin n) (pack p v)) g = E (iid p n) (fun x ↦ g (v ∘ x)) := by
  rw [← pack_replicas, mean_pack]

end

end

end Papers.arxiv_2611_05981.Weak
