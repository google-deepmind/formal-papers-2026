module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoCross

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.CommonItoMultichannel
open MeasureTheory ProbabilityTheory CommonItoCLM CommonItoCross
open scoped _root_.NNReal _root_.InnerProductSpace _root_.BigOperators
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  [∀ i, CommonItoIsometry.ForwardIndependent (W i) 𝓕 μ]
  (hW : ∀ i, IsPreBrownianReal (W i) μ) (hWm : ∀ i t, Measurable (W i t))

/-- The common predictable spacetime measure for an arbitrary sample space. -/
@[expose] def spacetimeMeasure (𝓕 : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) :=
  ((timeMeasureT T).prod μ).trim (predictable_le_prod 𝓕)

/-- The continuous linear map taking a predictable integrand to its terminal Itô integral
against Brownian coordinate `i`. -/
@[expose]
def channelIntegral (i : ι) (T : ℝ≥0) :
    Lp ℝ 2 (spacetimeMeasure 𝓕 μ T) →L[ℝ] Lp ℝ 2 μ :=
  itoIntegralCLMT (𝓕:=𝓕) (hW i) T (hWm i)

/-- The sum of the terminal Itô integrals of a family of integrands, each integrated against its
own Brownian coordinate. -/
@[expose] def sumIntegral (T : ℝ≥0) (f : ι → Lp ℝ 2 (spacetimeMeasure 𝓕 μ T)) : Lp ℝ 2 μ :=
  ∑ i, channelIntegral (𝓕:=𝓕) hW hWm i T (f i)

/-- Generic multi-channel bilinear Itô isometry. All assumptions are actual
Brownian laws, measurability and independence of actual processes. There is no
canonical-sample-space restriction, or integral/isometry supplied as a premise. -/
theorem sumIntegral_inner
    (hpair : ∀ i j, PairForwardIndependent (W i) (W j) 𝓕 μ)
    (hchannels : ∀ i j, i ≠ j → IndepFun (fun ω t ↦ W i t ω) (fun ω t ↦ W j t ω) μ)
    (T : ℝ≥0) (f g : ι → Lp ℝ 2 (spacetimeMeasure 𝓕 μ T)) :
    ⟪sumIntegral (𝓕:=𝓕) hW hWm T f, sumIntegral (𝓕:=𝓕) hW hWm T g⟫_ℝ =
      ∑ i, ⟪f i,g i⟫_ℝ := by
  classical
  simp only [sumIntegral, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · exact itoIntegralCLM_T_inner (𝓕:=𝓕) (hW i) T (hWm i) (f i) (g i)
  · intro j hj hji
    exact itoIntegral_cross_inner (hW j) (hW i) (hpair j i) (hchannels j i hji)
      (hWm j) (hWm i) T (f j) (g i)
  · simp

theorem sumIntegral_norm_sq
    (hpair : ∀ i j, PairForwardIndependent (W i) (W j) 𝓕 μ)
    (hchannels : ∀ i j, i ≠ j → IndepFun (fun ω t ↦ W i t ω) (fun ω t ↦ W j t ω) μ)
    (T : ℝ≥0) (f : ι → Lp ℝ 2 (spacetimeMeasure 𝓕 μ T)) :
    ‖sumIntegral (𝓕:=𝓕) hW hWm T f‖^2 = ∑ i, ‖f i‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using sumIntegral_inner hW hWm hpair hchannels T f f

end LinearStochastic.CommonItoMultichannel

end
end
end Papers.arxiv_2610_14975
