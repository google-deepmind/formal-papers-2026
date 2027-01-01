/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.Cubic

/-!
# The ordinary monomial expansion of (6.5)

The coefficient table is checked against the formula at arbitrary real
arguments, so this check is independent of the geometry of the witness.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

theorem five_expansion (b c s i e : ℝ) :
    evaluate (fun α => (fiveCubic α : ℝ)) ![b, c, s, i, e] =
      (2 / 3) * (b * c * (b + c) + (b + c) ^ 2 * (s + i)) +
      (b + c) * s * i + (1 / 3) * b * c * s +
      e * ((2 / 3) * b ^ 2 + b * c + i * (b + c) + s * (2 * b + c) + i * s) := by
  rw [five_cast, evaluate_cubic, sum_three_functions]
  norm_num [Fin.prod_univ_three, Fin.sum_univ_succ, five, realTable, fiveTable, extra,
    rationalDiagram, Diagram.table]
  ring

end Papers.HeineShephard.Arithmetic.Forcing
