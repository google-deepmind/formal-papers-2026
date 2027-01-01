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

public import Papers.arxiv_2611_05981.WeakUpdate

/-!
# The exact one-step ordinary density and its limit at fixed degree
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary TreeUpdate

variable {d N : ℕ} {A X : Type}

theorem pack_ae [Fintype A] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : CoreLaw.Dist A) (v : A → X)
    {P : X → Prop} (h : ∀ i, P (v i)) : ∀ᵐ x ∂(pack p v : Measure X), P x := by
  change ∀ᵐ x ∂(∑ a, ENNReal.ofReal (p.wt a) • Measure.dirac (v a)), P x
  rw [ae_finsetSum_measure_iff]
  exact fun a _ ↦ Measure.ae_smul_measure (by simpa using h a) _

/-- A star with prescribed child observations. -/
@[expose] def flatten (v : A → X) (y : Fin N → Row A d) : Star X d N :=
  (v ∘ (rows N d A).symm (values y), labels y)

theorem table_flat (v : A → X) (y : Fin N → Row A d) (g : X → ℝ) :
    table g (flatten v y) = array (g ∘ v) y := by
  funext j i
  change g (v (rows N d A ((rows N d A).symm (values y)) j i)) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem mass_flat (v : A → X) (y : Fin N → Row A d) (g : X → ℝ) :
    mass g (flatten v y) = F (g ∘ v) y := by rw [mass, table_flat]; rfl

theorem ratio_flat (v : A → X) (y : Fin N → Row A d) (g : X → ℝ) :
    ratio g (flatten v y) = clamp (root (g ∘ v) y) := by rw [ratio, table_flat]; rfl

theorem star_flat [Fintype A] [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (p : CoreLaw.Dist A) (v : A → X) (g : Star X d N → ℝ) :
    mean (starLaw (pack p v) d N) g =
      E (iid (row p d) N) (fun y ↦ g (flatten v y)) := by
  rw [star_expect]
  have he := E_star_flat p (fun x s ↦ g (v ∘ (rows N d A).symm x, s))
  simp only [Equiv.symm_apply_apply] at he
  exact he.symm

variable {μ : ProbabilityMeasure Observation}

theorem prior_positive (hd : 0 < d) (N : ℕ)
    (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ z ∂(starLaw μ d N : Measure (Star Observation d N)), 0 < mass pre z :=
  (star_ae μ d N hp).mono fun _ h ↦ mass_pos hd h

theorem finite_balance (Y : Signal) (hd : 0 < d) (N : ℕ) :
    Balance (starLaw (experiment Y) d N) (mass pre) (mass post) := by
  refine ⟨mass_continuous continuous_pre, mass_continuous continuous_post,
    mass_nonneg (fun z ↦ z.1.property), mass_nonneg (fun z ↦ z.2.property),
    prior_positive hd N (pack_ae _ _ (fun x ↦ Y.interior x)), fun n ↦ ?_⟩
  rw [experiment, star_flat, star_flat]
  simp only [smooth, mass_flat]
  exact Y.same.normalizer d N (fun x ↦ inverse n (normalizer (values x) (labels x)))

/-- Definition 6.3, tested at a prescribed degree. The Radon-Nikodym density
is the ratio of posterior to prior acceptance probabilities. -/
@[expose] def ordinaryAt (μ : ProbabilityMeasure Observation) (d N : ℕ)
    (f : Observation → ℝ) :=
  mean (starLaw μ d N) (fun z ↦ mass post z / mass pre z * f (output z))

theorem ordinaryAt_finite (Y : Signal) (hd : 0 < d) (N : ℕ) (f : Observation → ℝ) :
    ordinaryAt (experiment Y) d N f = (step Y hd N).test (unpack f) := by
  rw [ordinaryAt, experiment, star_flat, Signal.test, step, E_tilt]
  simp only [mass_flat, output, ratio_flat]
  rfl

variable {I : Type} {l : Filter I} [l.NeBot] {Y : I → Signal}

theorem star_balance (hd : 0 < d) (N : ℕ)
    (h : Tendsto (fun i ↦ experiment (Y i)) l (𝓝 μ))
    (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1) :
    Balance (starLaw μ d N) (mass pre) (mass post) :=
  balance_limit (star_limit h d N) (fun i ↦ finite_balance (Y i) hd N) (prior_positive hd N hp)

theorem step_limit (hd : 0 < d) (N : ℕ)
    (h : Tendsto (fun i ↦ experiment (Y i)) l (𝓝 μ))
    (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1)
    {f : Observation → ℝ} (hf : Continuous f) :
    Tendsto (fun i ↦ (step (Y i) hd N).test (unpack f)) l (𝓝 (ordinaryAt μ d N f)) := by
  obtain ⟨_, _, hb⟩ := bounded hf
  refine ((star_balance hd N h hp).converges (fun i ↦ finite_balance (Y i) hd N)
    (star_limit h d N) (output_score hf hb)).congr' (Eventually.of_forall fun i ↦ ?_)
  exact ordinaryAt_finite (Y i) hd N f

end

end

end Papers.arxiv_2611_05981.Weak
