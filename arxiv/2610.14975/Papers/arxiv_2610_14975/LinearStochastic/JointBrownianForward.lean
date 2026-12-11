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


public import Papers.arxiv_2610_14975.LinearStochastic.JointBrownian
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoIsometry

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.JointBrownian
open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal
variable (ι : Type*) [Fintype ι]

/-- The full future process vector is independent of the complete joint past. -/
theorem joint_past_independent_forward (s : ℝ≥0) :
    IndepFun (pastPath ι s) (fun ω : ι → (ℝ≥0 → ℝ) ↦ fun i u ↦
      process ι i (s+u) ω - process ι i s ω) (law ι) := by
  apply indepFun_pi_pair (fun _ : ι ↦ gaussianLimit)
    (fun _ ω (u : Set.Iic s) ↦ brownian u ω)
    (fun _ ω u ↦ brownian (s+u) ω - brownian s ω)
    (fun _ ↦ Measurable.of_eval (fun u ↦ measurable_brownian u))
    (fun _ ↦ Measurable.of_eval (fun u ↦
      (measurable_brownian (s+u)).sub (measurable_brownian s)))
  intro i
  exact (isBrownianReal_brownian.toIsPreBrownianReal.indepFun_shift s).symm

/-- Genuine common-filtration Brownian assumptions for every coordinate,
proved from the constructed joint model rather than supplied by a user. -/
instance commonForwardIndependent (i : ι) :
    CommonItoIsometry.ForwardIndependent (process ι i) (filtration ι) (law ι) where
  adapted t := (process_measurable_past ι i le_rfl).stronglyMeasurable
  indep s := by
    have h := (joint_past_independent_forward ι s).comp measurable_id (measurable_pi_apply i)
    exact h

end LinearStochastic.JointBrownian

end
end
end Papers.arxiv_2610_14975
