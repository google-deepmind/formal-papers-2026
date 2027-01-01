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

public import Papers.HeineShephard.Four.Family
public import Papers.HeineShephard.VolumePolynomial.MainSemialgebraicity

/-!
# Planar approximations in §5.6

The hierarchy tests a point of the coefficient simplex. The approximation
uses ordinary coefficients at the original scale of equation (4.1).
-/

@[expose] public section

namespace Papers.HeineShephard.Comparison

noncomputable section

open VolumePolynomials VolumePolynomials.SectionFour

/-- The normalized cubic in §5.6. -/
def cubicPoint (u b : ℝ) : Coefficients 3 3 :=
  (∑ α, family 2 u b α)⁻¹ • family 2 u b

/-- Three planar bodies realizing the cubic up to an error of at most
ε in each ordinary coefficient. -/
def PlanarApproximation (u b ε : ℝ) : Prop :=
  ∃ K : Fin 3 → Body 3, (∀ i, affineDimension (K i) = 2) ∧
    ∀ α, |coefficientMap K α - family 2 u b α| ≤ ε

end

end Papers.HeineShephard.Comparison
