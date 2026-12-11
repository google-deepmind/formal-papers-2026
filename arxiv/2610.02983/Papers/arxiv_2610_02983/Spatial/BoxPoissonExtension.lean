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

public import Papers.arxiv_2610_02983.Spatial.UpperBoxOddPoisson
public import Papers.arxiv_2610_02983.Spatial.OddReflectionBounds
public import Papers.arxiv_2610_02983.Spatial.SubdomainComposition

/-! Quantified original weak Dirichlet extensions, including exact recovery
and uniform bounds for the original value, gradient and right-hand side. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S T : Set (SpatialCoordinates d)}

/-- A Dirichlet Poisson solution on `T` extending the jet on `S`, with load, value and gradient
norms controlled by `C`. -/
@[expose]
def IsPoissonExtension (hST : S ⊆ T) (C : ℝ)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (f : Lp ℝ 2 (volume.restrict S))
    (v : WeakSobolevJet d 1 (volume.restrict T) T) (g : Lp ℝ 2 (volume.restrict T)) : Prop :=
  v ∈ dirichletJetSpace T ∧ IsWeakNegativeLaplacian v g ∧
  WeakSobolevJet.restrictSubdomain hST v=u ∧ ‖g‖ ≤ C*‖f‖ ∧
  ‖WeakSobolevJet.value v‖ ≤ C*‖WeakSobolevJet.value u‖ ∧
  ‖WeakSobolevJet.field 1 v‖ ≤ C*‖WeakSobolevJet.field 1 u‖

theorem exists_odd_dirichlet_extension (hS : IsOpen S) (hT : IsOpen T)
    (hconv : Convex ℝ S) (hb : Bornology.IsBounded S) (hne : S.Nonempty)
    (u : WeakSobolevJet d 1 (volume.restrict S) S) (hu : u ∈ dirichletJetSpace S)
    (f : Lp ℝ 2 (volume.restrict S)) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) (c : ℝ) (hST : S ⊆ T) (hRT : (coordinateReflection r c) ⁻¹' S ⊆ T)
    (hdisj : ∀ x ∈ S, coordinateReflection r c x ∉ S)
    (htest : ∀ φ : SpatialTest T, ∀ x ∈ frontier S, (φ.oddReflectionTest r c).value x = 0) :
    ∃ v g, IsPoissonExtension hST 2 u f v g := by
  let V := WeakSobolevJet.oddExtend hS u hu r c
  let F := oddExtendLp hS.measurableSet f r c
  refine ⟨WeakSobolevJet.restrictDomain T V,Physical.restrictRegionLp T F,
    WeakSobolevJet.oddExtend_mem hS hT u hu r c hST hRT,
    oddExtend_isWeakNegativeLaplacian hS hT hconv hb hne u hu f hf r c htest,?_,?_,?_,?_⟩
  · rw [WeakSobolevJet.restrictSubdomain_restrictDomain]
    exact oddExtend_restrict_original hS u hu r c hdisj
  · exact (Physical.restrictRegionLp_norm_le T F).trans (oddExtendLp_norm_le hS.measurableSet f r c)
  · rw [WeakSobolevJet.restrictDomain_value]
    exact (Physical.restrictRegionLp_norm_le T _).trans
        (WeakSobolevJet.oddExtend_value_norm_le hS u hu r c)
  · exact (Physical.restrictRegionLp_norm_le T _).trans
      (WeakSobolevJet.oddExtend_gradient_norm_le hS u hu r c)

theorem exists_lower_box_extension (a b : Fin d → ℝ) (hpos : ∀ j, a j < b j)
    (u : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (hu : u ∈ dirichletJetSpace (openCoordinateBox a b))
    (f : Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) :
    ∃ v g, IsPoissonExtension (lowerReflectedBox_contains_original a b hpos r) 2 u f v g :=
  exists_odd_dirichlet_extension (openCoordinateBox_isOpen a b) (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex a b) (openCoordinateBox_isBounded a b)
    (openCoordinateBox_nonempty a b hpos) u hu f hf r (a r)
    (lowerReflectedBox_contains_original a b hpos r) (lowerReflectedBox_contains_reflection a b r)
    (fun _ hx => lowerReflectedBox_no_original_overlap a b r hx)
      (lowerReflectedBox_test_boundary a b hpos r)

theorem exists_upper_box_extension (a b : Fin d → ℝ) (hpos : ∀ j, a j < b j)
    (u : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (hu : u ∈ dirichletJetSpace (openCoordinateBox a b))
    (f : Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) (hf : IsWeakNegativeLaplacian u f)
    (r : Fin d) :
    ∃ v g, IsPoissonExtension (upperReflectedBox_contains_original a b hpos r) 2 u f v g :=
  exists_odd_dirichlet_extension (openCoordinateBox_isOpen a b) (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex a b) (openCoordinateBox_isBounded a b)
    (openCoordinateBox_nonempty a b hpos) u hu f hf r (b r)
    (upperReflectedBox_contains_original a b hpos r) (upperReflectedBox_contains_reflection a b r)
    (fun _ hx => upperReflectedBox_no_original_overlap a b r hx)
      (upperReflectedBox_test_boundary a b hpos r)

end Papers.arxiv_2610_02983
