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

public import Papers.arxiv_2610_02983.Spatial.CompactTestHessianEnergy
public import Papers.arxiv_2610_02983.Spatial.WeakH2BoundedTest
public import Papers.arxiv_2610_02983.Spatial.WeakLaplacian

/-! Every original compactly supported smooth test has its actual H² jet.
The Hessian estimate follows from the proved interior energy identity,
and the resulting Laplacian is the sum of its genuine second derivatives. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983.SpatialTest
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The scalar L² Laplacian of the spatial test, obtained by summing its pure second
derivatives. -/
@[expose]
def laplacianLp (φ : SpatialTest S) : Lp ℝ 2 (volume.restrict S) :=
  ∑ i : Fin d, (φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ i)).derivativeLp
    (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem exists_H2_jet (hS : IsOpen S) (φ : SpatialTest S) :
    ∃ v : WeakSobolevJet d 2 (volume.restrict S) S,
      WeakSobolevJet.truncate (by decide : 1 ≤ 2) v = φ.sobolevJet ∧
      negativeLaplacian v = -φ.laplacianLp ∧
      ‖WeakSobolevJet.field 2 v‖^2 ≤ (Fintype.card (Sym (Fin d) 2) : ℝ)*‖φ.laplacianLp‖^2 := by
  obtain ⟨v,hv,hvn⟩ := exists_weakH2_of_gradient_test_bounds hS φ.sobolevJet
    (C := ‖φ.laplacianLp‖) (norm_nonneg _) (by
      intro i j ψ
      rw [φ.sobolevJet_derivative]
      have hw := (φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ i)).weakDerivative
        (EuclideanSpace.basisFun (Fin d) ℝ j) ψ
      rw [φ.derivativeTest_toLp] at hw
      rw [hw,abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (φ.hessian_component_norm_le_laplacian i j) (norm_nonneg _)))
  refine ⟨v,hv,?_,hvn⟩
  rw [negativeLaplacian_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hfirst := congrArg (fun w => derivativeComponent (Sym.cons i Sym.nil)
    (WeakSobolevJet.field 1 w)) hv
  change derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 v) = _ at hfirst
  rw [φ.sobolevJet_derivative] at hfirst
  have hw := v.property 1 (Sym.cons i Sym.nil) i
  change IsWeakSpatialDerivative (volume.restrict S) S _
    (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 v)) _ at hw
  rw [hfirst] at hw
  have ht := (φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ i)).weakDerivative
    (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [φ.derivativeTest_toLp] at ht
  exact hw.unique hS (ae_restrict_mem hS.measurableSet) ht

end Papers.arxiv_2610_02983.SpatialTest
