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

public import Papers.arxiv_2611_05981.WeakLimit

/-!
# Product laws for an ordinary star of fixed degree
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary TreeUpdate

variable {d N : ℕ} {A : Type} [Fintype A] {X : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- All child observations in clause order, together with all literal signs. -/
abbrev Star (X : Type) (d N : ℕ) := (Fin (N * d) → X) × (Fin N → Signs d)

/-- Independent child samples and independent fair signs. -/
@[expose] def starLaw (μ : ProbabilityMeasure X) (d N : ℕ) : ProbabilityMeasure (Star X d N) :=
  ⟨(replicas (Fin (N * d)) μ : Measure (Fin (N * d) → X)).prod
    (pack (iid (literals d) N) id : Measure (Fin N → Signs d)), inferInstance⟩

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem mean_star (μ : ProbabilityMeasure X) {g : Star X d N → ℝ}
    (hg : Integrable g (starLaw μ d N : Measure (Star X d N))) :
    mean (starLaw μ d N) g = mean (replicas (Fin (N * d)) μ) fun x ↦
      E (iid (literals d) N) fun s ↦ g (x, s) := by
  unfold mean
  refine (integral_prod g (μ := (replicas (Fin (N * d)) μ : Measure (Fin (N * d) → X)))
    (ν := (pack (iid (literals d) N) id : Measure (Fin N → Signs d))) hg).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mean_pack _ _ (fun s ↦ g (x, s)))

theorem star_pack (p : CoreLaw.Dist A) (v : A → X) (d N : ℕ) :
    starLaw (pack p v) d N = pack (pair (iid p (N * d)) (iid (literals d) N))
      (fun z ↦ (v ∘ z.1, z.2)) := by
  let := TopologicalSpace.metrizableSpaceMetric (Star X d N)
  refine measure_eq fun g _ hg ↦ ?_
  rw [mean_star _ (integrable _ hg.continuous), replicas_pack_mean, mean_pack, E_pair]

theorem star_expect (p : CoreLaw.Dist A) (v : A → X) (g : Star X d N → ℝ) :
    mean (starLaw (pack p v) d N) g =
      E (iid p (N * d)) (fun x ↦ E (iid (literals d) N) fun s ↦ g (v ∘ x, s)) := by
  rw [star_pack, mean_pack, E_pair]

theorem continuous_E (p : CoreLaw.Dist A) {Y : Type} [TopologicalSpace Y] {g : Y → A → ℝ}
    (hg : ∀ a, Continuous (fun y ↦ g y a)) : Continuous (fun y ↦ E p (g y)) :=
  continuous_finsetSum _ (fun a _ ↦ continuous_const.mul (hg a))

theorem star_limit {I : Type} {l : Filter I} {ν : I → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto ν l (𝓝 μ)) (d N : ℕ) :
    ∀ g : Star X d N → ℝ, Continuous g →
      Tendsto (fun i ↦ mean (starLaw (ν i) d N) g) l (𝓝 (mean (starLaw μ d N) g)) := by
  intro g hg
  have he (m : ProbabilityMeasure X) := mean_star m (integrable _ hg)
  simp only [he]
  exact mean_tendsto (replicas_tendsto _ h)
    (continuous_E _ fun _ ↦ hg.comp (continuous_id.prodMk continuous_const))

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem star_ae (μ : ProbabilityMeasure X) (d N : ℕ) {P : X → Prop}
    (h : ∀ᵐ x ∂(μ : Measure X), P x) :
    ∀ᵐ z ∂(starLaw μ d N : Measure (Star X d N)), ∀ i, P (z.1 i) := by
  have hp : ∀ᵐ x ∂(replicas (Fin (N * d)) μ : Measure (Fin (N * d) → X)), ∀ i, P (x i) := by
    exact ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ ↦ (μ : Measure X)) i).quasiMeasurePreserving.ae h
  exact (measurePreserving_fst (μ := (replicas (Fin (N * d)) μ : Measure (Fin (N * d) → X)))
    (ν := (pack (iid (literals d) N) id : Measure (Fin N → Signs d)))).quasiMeasurePreserving.ae hp

end

end

end Papers.arxiv_2611_05981.Weak
