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

public import Papers.arxiv_2611_05981.SymmetricUtility
public import Papers.arxiv_2611_05981.SymmetricUpdate

/-!
# Comparison of arbitrary Poisson cloud laws by likelihood tests
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ ν τ : Measure ℝ} {f ψ : ℝ → ℝ}

/-- Posterior order of Lemma 4.5. -/
@[expose] def Ordered (μ ν : Measure ℝ) :=
  ∀ ψ, Utility ψ → (∫ z, score ψ z ∂μ) ≤ ∫ z, score ψ z ∂ν

/-- Comparison on bounded homogeneous likelihood tests. -/
@[expose] def Below (μ ν : Measure ℝ) :=
  ∀ f, Test f → (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν

theorem Ordered.below (h : Ordered μ ν) : Below μ ν := by
  intro f hf
  simpa only [score_utility] using h _ (utility_valid hf)

theorem score_limit (hm : Admissible μ) (hp : Utility ψ) :
    Tendsto (fun n : ℕ ↦ ∫ z, min (score ψ z) n ∂μ) atTop (𝓝 (∫ z, score ψ z ∂μ)) := by
  obtain ⟨C, _, hC⟩ := hp.bound
  refine tendsto_integral_of_dominated_convergence (fun z ↦ cosh z * C)
    (fun n ↦ ((score_cont hp).min continuous_const).measurable.aestronglyMeasurable)
    (hm.moment.mul_const _) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
    (Eventually.of_forall fun z ↦ ?_)
  · rw [norm_of_nonneg ((hp.clip (Nat.cast_nonneg n)).nonneg z)]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hC z) (cosh_pos _).le)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (score ψ z)] with n hn
  exact (min_eq_left hn).symm

theorem Below.ordered (h : Below μ ν) (hm : Admissible μ) (hn : Admissible ν) :
    Ordered μ ν := fun _ hp ↦
  le_of_tendsto_of_tendsto' (score_limit hm hp) (score_limit hn hp)
    (fun n ↦ h _ (hp.clip (Nat.cast_nonneg n)))

theorem test_int (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Test f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  refine (integrable_const C).mono' (test_cont hf).measurable.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_of_nonneg (hf.nonneg _)]
  exact hC _

theorem Below.trans (h : Below μ ν) (h' : Below ν τ) : Below μ τ :=
  fun _ hf ↦ (h _ hf).trans (h' _ hf)

theorem Below.mirror (h : Below μ ν) : Below (mirror μ) (mirror ν) := by
  intro f hf
  rw [mirror_integral _ (test_cont hf).measurable, mirror_integral _ (test_cont hf).measurable]
  exact h _ hf.reflect

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Below.add (h : Below μ ν) {ρ : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ρ]
    (h' : Below τ ρ) : Below (μ + τ) (ν + ρ) := by
  intro f hf
  rw [integral_add_measure (test_int _ hf) (test_int _ hf),
    integral_add_measure (test_int _ hf) (test_int _ hf)]
  exact add_le_add (h _ hf) (h' _ hf)

theorem convolution_int (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Test f) : Integrable (fun x ↦ ∫ y, f (x + y) ∂ν) μ := by
  have hi := test_int (μ ∗ ν) hf
  simpa only [norm_of_nonneg (hf.nonneg _)] using ((integrable_conv_iff hi.1).mp hi).2

theorem Below.conv (h : Below μ ν) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Below (τ ∗ μ) (τ ∗ ν) := by
  intro f hf
  rw [integral_conv (test_int _ hf), integral_conv (test_int _ hf)]
  exact integral_mono (convolution_int _ _ hf) (convolution_int _ _ hf)
    (fun x ↦ h _ (hf.translate x))

theorem Below.powers (h : Below μ ν) (n : ℕ) : Below (power μ n) (power ν n) := by
  induction n with
  | zero => rw [power, power]; exact fun _ _ ↦ le_rfl
  | succ n ih =>
    rw [power, power]
    refine (ih.conv μ).trans ?_
    rw [Measure.conv_comm μ, Measure.conv_comm ν]
    exact h.conv _

theorem Below.exponential (h : Below μ ν) : Below (series μ) (series ν) := by
  intro f hf
  have he (ρ : Measure ℝ) [IsFiniteMeasure ρ] :=
    integrable_sum_measure_iff.mp (test_int (series ρ) hf)
  have hi (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Summable (fun n ↦ ∫ z, f z ∂coeff ρ n) := by
    simpa only [norm_of_nonneg (hf.nonneg _)] using (he ρ).2
  rw [series, series, integral_sum_measure (test_int (series μ) hf),
    integral_sum_measure (test_int (series ν) hf)]
  refine (hi μ).tsum_le_tsum (fun n ↦ ?_) (hi ν)
  rw [integral_coeff, integral_coeff]
  exact div_le_div_of_nonneg_right (h.powers n _ hf) (by positivity)

end

end

end Papers.arxiv_2611_05981.Symmetric
