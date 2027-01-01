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

public import Papers.HeineShephard.Five.PrismNormals
public import Papers.HeineShephard.VolumePolynomial.PolyhedralBasis

/-!
# First variation at a prism

After replacing the varying body by the product of its projections, the
volume factors. Differentiate this product at zero to separate the base
contribution and the contribution from the remaining coordinates.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarExtrusion BodySupport Set MeasureTheory Module Filter
open BinaryMixed PlanarMixedForm PolytopeGeometry
open scoped Pointwise Topology

variable {m d : ℕ}

theorem volume_derivative (K X : Body d) :
    HasDerivWithinAt (fun t : ℝ => bodyVolume (K + t • X))
      ((d : ℝ) * coefficient volume d K X 1) (Ioi 0) 0 := by
  let a := coefficient volume d K X
  let f := BinarySimplex.univariate d a
  have he (t : ℝ) (ht : 0 ≤ t) : bodyVolume (K + t • X) = f.eval t := by
    have hh := binary_volume_formula volume (show finrank ℝ (Space d) = d by simp)
      K X zero_le_one ht
    rw [one_smul] at hh
    exact hh.trans (BinarySimplex.eval_univariate _ _ _).symm
  have hd : f.derivative.eval 0 = (d : ℝ) * a 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    cases d with
    | zero => simp [f, BinarySimplex.univariate]
    | succ d =>
      simp only [f, zero_add, BinarySimplex.coeff_univariate a (Nat.succ_pos d),
        Nat.choose_one_right, Nat.cast_zero, zero_add, mul_one]
  rw [← show f.derivative.eval 0 = (d : ℝ) * coefficient volume d K X 1 from hd]
  exact (f.hasDerivAt 0).hasDerivWithinAt.congr (fun t ht => he t ht.le) (he _ le_rfl)

/-- One argument X and all remaining arguments K. -/
def first (K X : Body (d + 1)) : ℝ :=
  mixedVolume volume (Fin.cons X (fun _ : Fin d => K))

theorem first_eq (K X : Body (d + 1)) :
    first K X = coefficient volume (d + 1) K X 1 := by
  unfold first coefficient
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [patternBody, firstPattern]

theorem first_derivative (K X : Body (d + 1)) :
    HasDerivWithinAt (fun t : ℝ => bodyVolume (K + t • X))
      (((d + 1 : ℕ) : ℝ) * first K X) (Ioi 0) 0 := by
  rw [first_eq]
  exact volume_derivative _ _

/-- Only the horizontal projection remains after subtracting the first
variations at two prisms whose bases have equal area. -/
theorem first_prism {B : ConvexBody Plane} {C : Body m}
    (hf : IsFiniteHull (prism B C : Set (Space (m + 2))))
    (hi : 0 ∈ interior (prism B C : Set (Space (m + 2)))) (X : Body (m + 2)) :
    ((m + 2 : ℕ) : ℝ) * first (prism B C) X =
      2 * mixedArea volume (mapBody (front m) X) B * bodyVolume C +
        volume.real (B : Set Plane) * (m * coefficient volume m C (mapBody (back m) X) 1) := by
  have he := (hasDerivWithinAt_area_add_smul volume PlanarCorner.plane_finrank
    B (mapBody (front m) X)).mul (volume_derivative C (mapBody (back m) X))
  simp only [body_zero_smul, add_zero] at he
  rw [show first (prism B C) X = first (prism B C) (box X) from mixed_box hf hi X]
  have h := first_derivative (prism B C) (box X)
  apply (uniqueDiffWithinAt_Ioi 0).eq_deriv _ h
  have ht (t : ℝ) : bodyVolume (prism B C + t • box X) =
      volume.real ((B + t • mapBody (front m) X : ConvexBody Plane) : Set Plane) *
      bodyVolume (C + t • mapBody (back m) X) := by
    rw [box, prism_smul, prism_add, prism_volume]
  exact he.congr (fun t _ => ht t) (ht 0)

end Papers.HeineShephard.Comparison.Sharp

end
