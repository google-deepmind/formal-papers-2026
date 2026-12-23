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

public import Papers.arxiv_2611_05981.RandomFormula
public import Mathlib.Analysis.Real.Sqrt

/-! # Finite error bound before the asymptotic estimates in §7. -/

namespace Papers.arxiv_2611_05981

public section

/-- The regularity, proximity and Poisson repair contributions to the mean failure
probability on the solution-count event. The last term includes both changes of law. -/
@[expose] noncomputable def connectBound (n k m b : ℕ) (ρ : ℝ) : ℝ :=
  1 / (n : ℝ) ^ 4 + b * Real.exp (-4 * n / (b : ℝ)) +
    2 * (15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) *
      (2 * (b + 1 : ℝ) * Real.exp (-4 * ρ ^ 10 * n) + b * Real.exp (-(ρ ^ 8) * n))) *
      cutoffFactor n k m ^ 2 * Real.exp (2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k)

end

end Papers.arxiv_2611_05981
