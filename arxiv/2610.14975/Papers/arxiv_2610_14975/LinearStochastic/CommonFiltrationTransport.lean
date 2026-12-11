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


public import Papers.arxiv_2610_14975.LinearStochastic.TrimInclusion
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoCLM

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.CommonFiltrationTransport
open MeasureTheory ProbabilityTheory CommonItoCLM
open scoped _root_.NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ}

/-- The linear isometry that views a predictable L² integrand for the smaller filtration as an
integrand for the larger one. -/
@[expose]
def integrandInclusion (h : 𝓕 ≤ 𝓖) (T : ℝ≥0) :
    Lp ℝ 2 (((timeMeasureT T).prod μ).trim (predictable_le_prod 𝓕)) →ₗᵢ[ℝ]
      Lp ℝ 2 (((timeMeasureT T).prod μ).trim (predictable_le_prod 𝓖)) :=
  TrimInclusion.inclusion _ (predictable_le_prod 𝓕) (predictable_le_prod 𝓖)
    (TrimInclusion.predictable_mono h)

/-- The same simple process viewed in a larger filtration by enlarging the σ-algebra for each of
its coefficients. -/
@[expose]
def simpleLift (h : 𝓕 ≤ 𝓖) (V : SimpleProcess ℝ 𝓕) : SimpleProcess ℝ 𝓖 where
  valueBot := V.valueBot
  value := V.value
  le_of_mem_support_value := V.le_of_mem_support_value
  measurable_valueBot := V.measurable_valueBot.mono (h 0) le_rfl
  measurable_value' p _ := (V.measurable_value p).mono (h p.1) le_rfl
  bounded_valueBot := V.bounded_valueBot
  bounded_value := V.bounded_value

theorem simpleLift_coe (h : 𝓕 ≤ 𝓖) (V : SimpleProcess ℝ 𝓕) :
    (⇑(simpleLift h V)) = ⇑V := rfl

variable {B : ℝ≥0 → Ω → ℝ}
  [CommonItoIsometry.ForwardIndependent B 𝓕 μ]
  [CommonItoIsometry.ForwardIndependent B 𝓖 μ]
  (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))

/-- The lift of a simple process to the larger filtration that preserves the bound `T` on the
right endpoints of its active intervals. -/
@[expose]
def boundedLift (h : 𝓕 ≤ 𝓖) (T : ℝ≥0)
    (V : TBoundedSP (𝓕 := 𝓕) T hBm) : TBoundedSP (𝓕 := 𝓖) T hBm :=
  ⟨simpleLift h V.1,V.2⟩

omit [CommonItoIsometry.ForwardIndependent B 𝓕 μ] [CommonItoIsometry.ForwardIndependent B 𝓖 μ] in
/-- Actual sample functions agree after embedding a simple integrand into the
larger predictable sigma algebra. -/
theorem inclusion_simple (h : 𝓕 ≤ 𝓖) (T : ℝ≥0)
    (V : TBoundedSP (𝓕 := 𝓕) T hBm) :
    integrandInclusion (μ := μ) h T (simpleAssemblyT (𝓕 := 𝓕) T hBm V) =
      simpleAssemblyT (𝓕 := 𝓖) T hBm (boundedLift hBm h T V) := by
  apply Lp.ext
  apply (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable (predictable_le_prod 𝓖)
    (Lp.stronglyMeasurable _)
  have h1 := TrimInclusion.inclusion_ambient_ae ((timeMeasureT T).prod μ)
    (predictable_le_prod 𝓕) (predictable_le_prod 𝓖) (TrimInclusion.predictable_mono h)
    (simpleAssemblyT (𝓕 := 𝓕) (μ := μ) T hBm V)
  have h2 := ae_eq_of_ae_eq_trim
    (memLp_uncurry_trim_T (𝓕 := 𝓕) (μ := μ) T hBm V.1).coeFn_toLp
  have h3 := ae_eq_of_ae_eq_trim
    (memLp_uncurry_trim_T (𝓕 := 𝓖) (μ := μ) T hBm (boundedLift hBm h T V).1).coeFn_toLp
  exact h1.trans (h2.trans h3.symm)

/-- Finite stochastic increment sums are unchanged by the filtration lift. -/
theorem ito_simple_lift (h : 𝓕 ≤ 𝓖) (T : ℝ≥0)
    (V : TBoundedSP (𝓕 := 𝓕) T hBm) :
    itoAssemblyT (𝓕 := 𝓖) hB T hBm (boundedLift hBm h T V) =
      itoAssemblyT (𝓕 := 𝓕) hB T hBm V := by
  rfl

/-- The two actual continuous Itô extensions agree when the same integrand is
viewed in a larger admissible filtration. -/
theorem integral_inclusion (h : 𝓕 ≤ 𝓖) (T : ℝ≥0)
    (f : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBm)) :
    itoIntegralCLMT (𝓕 := 𝓖) hB T hBm (integrandInclusion h T f) =
      itoIntegralCLMT (𝓕 := 𝓕) hB T hBm f := by
  refine (simpleAssembly_T_denseRange (𝓕 := 𝓕) (μ := μ) T hBm).induction_on f
    (isClosed_eq ((itoIntegralCLMT (𝓕 := 𝓖) hB T hBm).continuous.comp
      (integrandInclusion h T).continuous) (itoIntegralCLMT (𝓕 := 𝓕) hB T hBm).continuous) ?_
  intro V
  rw [inclusion_simple hBm h T V,itoIntegralCLM_T_simpleAssembly_T,
    itoIntegralCLM_T_simpleAssembly_T]
  exact ito_simple_lift hB hBm h T V

end LinearStochastic.CommonFiltrationTransport

end
end
end Papers.arxiv_2610_14975
