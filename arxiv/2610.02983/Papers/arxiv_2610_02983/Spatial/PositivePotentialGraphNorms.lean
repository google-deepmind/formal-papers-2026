module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.DirichletPositivePotential

/-! Explicit equivalence of graph norms on the common operator domain. -/

public section

namespace Papers.arxiv_2610_02983.CoerciveForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two graph norms `‖x‖ + ‖Ax‖` and `‖x‖ + ‖(A + P)x‖` dominate each other
with the same constant `1 + ‖P‖` for a bounded perturbation. -/
theorem boundedPerturbation_graph_norms (a : CoerciveForm H V) (P : H →L[ℝ] H)
    (z : a.domain) :
    ‖(z : H)‖ + ‖a.operator z‖ ≤ (1 + ‖P‖) * (‖(z : H)‖ + ‖a.operator z + P (z : H)‖) ∧
      ‖(z : H)‖ + ‖a.operator z + P (z : H)‖ ≤ (1 + ‖P‖) * (‖(z : H)‖ + ‖a.operator z‖) := by
  have hP := P.le_opNorm (z : H)
  have hsub : ‖a.operator z‖ ≤ ‖a.operator z + P (z : H)‖ + ‖P (z : H)‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (a.operator z + P (z : H)) (P (z : H))
  constructor
  · nlinarith only [hsub, hP, mul_nonneg (norm_nonneg P) (norm_nonneg (a.operator z + P (z : H)))]
  · nlinarith only [norm_add_le (a.operator z) (P (z : H)), hP,
      mul_nonneg (norm_nonneg P) (norm_nonneg (a.operator z))]

end Papers.arxiv_2610_02983.CoerciveForm
