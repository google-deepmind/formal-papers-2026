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


public import Papers.arxiv_2610_14975.LinearStochastic.JointBrownianForward
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoCLM

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.JointBrownian
open MeasureTheory ProbabilityTheory
open scoped _root_.NNReal _root_.InnerProductSpace
variable (ι : Type*) [Fintype ι]

/-- One common predictable spacetime measure for all Brownian channels. -/
@[expose]
def predictableMeasure (T : ℝ≥0) :=
  ((CommonItoCLM.timeMeasureT T).prod (law ι)).trim (predictable_le_prod (filtration ι))

/-- Full predictable L² integration against channel i, under the common joint
filtration. This is the constructed dense extension, not a supplied operator. -/
@[expose]
def itoIntegral (i : ι) (T : ℝ≥0) :
    Lp ℝ 2 (predictableMeasure ι T) →L[ℝ] Lp ℝ 2 (law ι) :=
  CommonItoCLM.itoIntegralCLMT (𝓕 := filtration ι)
    (process_isBrownian ι i).toIsPreBrownianReal T (process_measurable ι i)

theorem itoIntegral_norm (i : ι) (T : ℝ≥0) (f : Lp ℝ 2 (predictableMeasure ι T)) :
    ‖itoIntegral ι i T f‖ = ‖f‖ :=
  CommonItoCLM.itoIntegralCLM_T_norm (𝓕 := filtration ι)
    (process_isBrownian ι i).toIsPreBrownianReal T (process_measurable ι i) f

/-- Bilinear isometry for arbitrary joint-predictable L² integrands. -/
theorem itoIntegral_inner (i : ι) (T : ℝ≥0)
    (f g : Lp ℝ 2 (predictableMeasure ι T)) :
    ⟪itoIntegral ι i T f, itoIntegral ι i T g⟫_ℝ = ⟪f,g⟫_ℝ :=
  CommonItoCLM.itoIntegralCLM_T_inner (𝓕 := filtration ι)
    (process_isBrownian ι i).toIsPreBrownianReal T (process_measurable ι i) f g

/-- Consistency with the literal finite sum over arbitrary overlapping
predictable rectangles: there is no selected time grid in this definition. -/
theorem itoIntegral_simple (i : ι) (T : ℝ≥0)
    (V : CommonItoCLM.TBoundedSP (𝓕 := filtration ι) T (process_measurable ι i)) :
    itoIntegral ι i T
      (CommonItoCLM.simpleAssemblyT (𝓕 := filtration ι) (μ := law ι)
        T (process_measurable ι i) V) =
      CommonItoL2.itoSimpleLp (process_isBrownian ι i).toIsPreBrownianReal
        (process_measurable ι i) V.val :=
  CommonItoCLM.itoIntegralCLM_T_simpleAssembly_T (𝓕 := filtration ι)
    (process_isBrownian ι i).toIsPreBrownianReal T (process_measurable ι i) V

end LinearStochastic.JointBrownian

end
end
end Papers.arxiv_2610_14975
