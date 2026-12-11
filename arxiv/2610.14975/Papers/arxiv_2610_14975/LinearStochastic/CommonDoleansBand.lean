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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonNaturalIntegral
public import Papers.arxiv_2610_14975.LinearStochastic.CommonIntegrandSupport
public import Papers.arxiv_2610_14975.MathFin.Foundations.DoleansStepRepresentation

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.CommonDoleansBand
open MeasureTheory ProbabilityTheory CommonItoCLM
open scoped _root_.NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  [hF : CommonItoIsometry.ForwardIndependent B 𝓕 μ]
  (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))

include hF in
omit [IsProbabilityMeasure μ] in
/-- The actual scalar natural filtration is contained in any given filtration
for which the same process is strongly adapted. -/
theorem natural_le : MathFin.ItoIntegralL2.natFiltration hBm ≤ 𝓕 := by
  intro t
  refine iSup_le fun s => iSup_le fun hs => ?_
  exact ((hF.adapted s).measurable.mono (𝓕.mono hs) le_rfl).comap_le

/-- The actual Doléans exponential band formula in an admissible common
filtration. It is transported from the proved scalar formula via the proved
canonical integrand inclusion and integral equality. -/
theorem band_mem_range (hBc : ∀ ω, Continuous fun t => B t ω)
    (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (σ : ℝ) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBm),
      (∀ᵐ p ∂trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBm, p.1 ≤ a → φ p = 0) ∧
      (∀ᵐ p ∂trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBm, b < p.1 → φ p = 0) ∧
      (fun ω => Real.exp (σ * B b ω - σ ^ 2 * (b : ℝ) / 2) -
        Real.exp (σ * B a ω - σ ^ 2 * (a : ℝ) / 2)) =ᵐ[μ]
          itoIntegralCLMT (𝓕 := 𝓕) hB T hBm φ := by
  let : CommonItoIsometry.ForwardIndependent B (MathFin.ItoIntegralL2.natFiltration hBm) μ :=
    CommonNaturalIntegral.naturalForward hB hBm
  obtain ⟨φ,ha,hb,he⟩ := MathFin.constDoleans_band_mem_range hB hBm hBc a b T hab hbT σ
  let h := natural_le (μ := μ) (𝓕 := 𝓕) hBm
  refine ⟨CommonFiltrationTransport.integrandInclusion h T φ,
    CommonIntegrandSupport.inclusion_vanishes_before h T a φ ha,
    CommonIntegrandSupport.inclusion_vanishes_after h T b φ hb, ?_⟩
  have hi := CommonFiltrationTransport.integral_inclusion hB hBm h T φ
  rw [CommonNaturalIntegral.common_eq_natural hB hBm T] at hi
  rw [hi]
  exact he

end LinearStochastic.CommonDoleansBand

end
end
end Papers.arxiv_2610_14975
