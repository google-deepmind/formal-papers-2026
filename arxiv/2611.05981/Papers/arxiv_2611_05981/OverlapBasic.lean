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

/-!
# Overlaps of assignments in Appendix A

The coordinate products are sampled without replacement. We use the convention
of zero for the average over an empty family and for the bias of an empty word.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset

noncomputable section

variable {n : ℕ}

/-- Agreement signs of two assignments. -/
@[expose] def agreement (x y : Assignment n) (i : Fin n) : ℝ := if x i = y i then 1 else -1

/-- The mean product of a uniformly chosen set of `j` distinct coordinates. -/
@[expose] def averageProd (z : Fin n → ℝ) (j : ℕ) : ℝ :=
  if j ≤ n then (∑ A ∈ powersetCard j univ, ∏ i ∈ A, z i) / n.choose j else 0

/-- Average sign, denoted by `R` for agreement signs. -/
@[expose] def bias (z : Fin n → ℝ) : ℝ :=
  if 0 < n then (∑ i, z i) / n else 0

/-- The square of the normalized agreement sum, denoted by `X^2` in Appendix A. -/
@[expose] def energy (x y : Assignment n) : ℝ := n * bias (agreement x y) ^ 2

theorem abs_agreement (x y : Assignment n) (i : Fin n) : |agreement x y i| = 1 := by
  unfold agreement
  split <;> simp

end

end

end Papers.arxiv_2611_05981.Weighted
