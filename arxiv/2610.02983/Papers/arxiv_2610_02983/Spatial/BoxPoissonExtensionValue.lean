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

public import Papers.arxiv_2610_02983.Spatial.OddPoissonExtensionValue

/-! Box reflection witnesses with exact global value formulas. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem exists_lower_box_extension_value (a b : Fin d → ℝ) (hpos : ∀ j, a j < b j)
    (u : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (hu : u ∈ dirichletJetSpace (openCoordinateBox a b))
    (f : Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) :
    ∃ v g, IsPoissonExtension (lowerReflectedBox_contains_original a b hpos r) 2 u f v g ∧
      zeroExtendLp (openCoordinateBox_isOpen _ _).measurableSet (WeakSobolevJet.value v)=
        coordinateOddPart r (a r)
          (zeroExtendLp (openCoordinateBox_isOpen a b).measurableSet (WeakSobolevJet.value u)) :=
  exists_odd_dirichlet_extension_value (openCoordinateBox_isOpen a b) (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex a b) (openCoordinateBox_isBounded a b)
    (openCoordinateBox_nonempty a b hpos) u hu f hf r (a r)
    (lowerReflectedBox_contains_original a b hpos r) (lowerReflectedBox_contains_reflection a b r)
    (fun _ hx => lowerReflectedBox_no_original_overlap a b r hx)
      (lowerReflectedBox_test_boundary a b hpos r)

theorem exists_upper_box_extension_value (a b : Fin d → ℝ) (hpos : ∀ j, a j < b j)
    (u : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (hu : u ∈ dirichletJetSpace (openCoordinateBox a b))
    (f : Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) :
    ∃ v g, IsPoissonExtension (upperReflectedBox_contains_original a b hpos r) 2 u f v g ∧
      zeroExtendLp (openCoordinateBox_isOpen _ _).measurableSet (WeakSobolevJet.value v)=
        coordinateOddPart r (b r)
          (zeroExtendLp (openCoordinateBox_isOpen a b).measurableSet (WeakSobolevJet.value u)) :=
  exists_odd_dirichlet_extension_value (openCoordinateBox_isOpen a b) (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex a b) (openCoordinateBox_isBounded a b)
    (openCoordinateBox_nonempty a b hpos) u hu f hf r (b r)
    (upperReflectedBox_contains_original a b hpos r) (upperReflectedBox_contains_reflection a b r)
    (fun _ hx => upperReflectedBox_no_original_overlap a b r hx)
      (upperReflectedBox_test_boundary a b hpos r)

end Papers.arxiv_2610_02983
