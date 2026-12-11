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


public import Papers.arxiv_2610_14975.LinearStochastic.ContinuousDoobL2
public import Papers.arxiv_2610_14975.LinearStochastic.LinearDuality

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Continuous S² paths have continuous actual expected quadratic products.
The dominating integrable function is the genuine squared path supremum. -/
noncomputable section
namespace LinearStochastic.ContinuousQuadraticExpectation
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal _root_.InnerProductSpace
open ContinuousDoobL2
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem continuousOn_expected_product (T : ℝ≥0) (R : ℝ≥0 → Ω → E)
    (hm : ∀ t, AEStronglyMeasurable (R t) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => R t ω) (Iic T))
    (h2 : MemLp (pathSup R T) 2 μ) (A B : E →L[ℝ] E) :
    ContinuousOn (fun t => ∫ ω, inner ℝ (A (R t ω)) (B (R t ω)) ∂μ) (Iic T) := by
  apply continuousOn_of_dominated (bound := fun ω => (‖A‖ * ‖B‖) * (pathSup R T ω)^2)
  · intro t _
    exact (A.continuous.comp_aestronglyMeasurable (hm t)).inner
      (B.continuous.comp_aestronglyMeasurable (hm t))
  · intro t ht
    filter_upwards [hc] with ω hc
    have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    have hb : BddAbove (range (fun s : Iic T => ‖R s.val ω‖)) := by
      simpa only [image_eq_range] using hcomp.bddAbove_image hc.norm
    have hs : ‖R t ω‖ ≤ pathSup R T ω := le_ciSup hb ⟨t,ht⟩
    calc
      ‖inner ℝ (A (R t ω)) (B (R t ω))‖ ≤ ‖A (R t ω)‖ * ‖B (R t ω)‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖R t ω‖) * (‖B‖ * ‖R t ω‖) :=
        mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖A‖ * ‖B‖) * ‖R t ω‖^2 := by ring
      _ ≤ (‖A‖ * ‖B‖) * (pathSup R T ω)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact h2.integrable_sq.const_mul _
  · filter_upwards [hc] with ω hc
    exact (A.continuous.comp_continuousOn hc).inner (B.continuous.comp_continuousOn hc)

end LinearStochastic.ContinuousQuadraticExpectation

end
end
end Papers.arxiv_2610_14975
