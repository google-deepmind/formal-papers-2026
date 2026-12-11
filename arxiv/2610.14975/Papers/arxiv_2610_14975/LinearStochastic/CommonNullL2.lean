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


public import Papers.arxiv_2610_14975.LinearStochastic.CommonFiltrationCompletion

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.CommonNullL2
open MeasureTheory ProbabilityTheory CommonNullAugmentation
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Adjoining ambient null events adds no actual L² random variables modulo
almost-everywhere equality. The proof uses true conditional expectations. -/
theorem measurable_of_null_augmented {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (F : Lp ℝ 2 μ) (hF : AEStronglyMeasurable[m ⊔ nullsAlg mΩ μ] F μ) :
    AEStronglyMeasurable[m] F μ := by
  have ha : m ⊔ nullsAlg mΩ μ ≤ mΩ := sup_le hm nullsAlg_le
  have he : μ[(F : Ω → ℝ) | m] =ᵐ[μ] F :=
    (condExp_sup_nulls hm ((Lp.memLp F).integrable one_le_two)).symm.trans
      (condExp_of_aestronglyMeasurable' ha hF ((Lp.memLp F).integrable one_le_two))
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr he

end LinearStochastic.CommonNullL2

end
end
end Papers.arxiv_2610_14975
