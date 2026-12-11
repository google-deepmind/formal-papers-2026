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
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/- This submission modified the file for the Formal Papers namespace and module system. -/


/- Vendored from BrownianMotion 5c2a915460b5 for Lean 4.36. See provenance.json. -/

public import Papers.arxiv_2610_14975.BrownianMotion.StochasticIntegral.Predictable
import Mathlib.Probability.Process.Predictable

namespace Papers.arxiv_2610_14975

open Papers.arxiv_2610_14975

/-! # L2M space

-/

public section

open _root_.MeasureTheory Filter Function TopologicalSpace
open scoped _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {T Ω E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderBot T]
  [OrderTopology T] [MeasurableSpace T] [BorelSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : T → Ω → E} {𝓕 : Filtration T mΩ}

-- this will be specialized in a later definition to the measure
-- coming from the quadratic variation of a martingale
/-- L2 space of predictable processes with respect to a product measure. -/
noncomputable
def L2Predictable (μ : Measure T) (P : Measure Ω) := Lp E 2 ((μ.prod P).trim 𝓕.predictable_le_prod)

end ProbabilityTheory
end
end Papers.arxiv_2610_14975
