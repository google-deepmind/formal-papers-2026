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


public import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Papers.arxiv_2610_14975

public section


/-!
The Hilbert-space fact used at the beginning of `lem:approximate`.
This theorem is genuinely infinite-dimensional. It does not identify an
SDE terminal map's adjoint with the BSDE observation; that stochastic
duality identity remains to be proved separately.
-/

namespace LinearStochastic.HilbertDuality

variable {U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem dense_range_iff_adjoint_ker_eq_bot (M : U →L[ℝ] Y) :
    (LinearMap.range M.toLinearMap).topologicalClosure = ⊤ ↔
      LinearMap.ker (ContinuousLinearMap.adjoint M).toLinearMap = ⊥ := by
  rw [Submodule.topologicalClosure_eq_top_iff, M.orthogonal_range]

end LinearStochastic.HilbertDuality
end
end Papers.arxiv_2610_14975
