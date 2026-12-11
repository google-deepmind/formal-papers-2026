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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoCLM
public import Papers.arxiv_2610_14975.MathFin.Foundations.ItoIntegralCLM

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.CommonNaturalIntegral
open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))

include hB

omit [IsProbabilityMeasure μ] in
/-- The whole future process is independent of the actual scalar natural past. -/
theorem naturalForward : CommonItoIsometry.ForwardIndependent B
    (MathFin.ItoIntegralL2.natFiltration hBm) μ where
  adapted := (ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian hB hBm).stronglyAdapted
  indep s := by
    have h := (hB.indepFun_shift s).symm
    apply indep_of_indep_of_le_left h
    refine iSup₂_le fun u hu => ?_
    have hBu : B u = (fun p : Set.Iic s → ℝ => p ⟨u,hu⟩) ∘
      (fun ω (t : Set.Iic s) => B t ω) := rfl
    rw [hBu,←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- The common-filtration integral specializes to the original scalar-natural
MathFin integral. Both are the same continuous extension of actual increments. -/
theorem common_eq_natural (T : ℝ≥0) :
    @CommonItoCLM.itoIntegralCLMT Ω mΩ μ _ B
      (MathFin.ItoIntegralL2.natFiltration hBm) (naturalForward hB hBm) hB T hBm =
    MathFin.ItoIntegralCLM.itoIntegralCLMT hB T hBm := by
  rfl

end LinearStochastic.CommonNaturalIntegral

end
end
end Papers.arxiv_2610_14975
