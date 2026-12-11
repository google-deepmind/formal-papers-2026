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

public import Papers.arxiv_2610_02983.Spatial.SpatialTestDerivative
public import Papers.arxiv_2610_02983.Spatial.TestPoincare

/-! Exact Hessian--Laplacian energy for actual compactly supported smooth
tests. This interior identity has no boundary term; extending it to
Dirichlet functions with nonzero normal derivative requires separate work. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983.SpatialTest
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem mixed_derivative_norm_sq (φ : SpatialTest S) (e f : SpatialCoordinates d) :
    ‖(φ.derivativeTest e).derivativeLp (volume.restrict S) f‖^2 =
      inner ℝ ((φ.derivativeTest e).derivativeLp (volume.restrict S) e)
        ((φ.derivativeTest f).derivativeLp (volume.restrict S) f) := by
  have h1 := (φ.derivativeTest e).weakDerivative e ((φ.derivativeTest f).derivativeTest f)
  have h2 := (φ.derivativeTest e).weakDerivative f ((φ.derivativeTest f).derivativeTest e)
  simp only [derivativeTest_toLp] at h1 h2
  rw [(φ.derivativeTest f).derivativeTest_derivativeLp_commute f e (volume.restrict S)] at h1
  rw [φ.derivativeTest_derivativeLp_commute f e (volume.restrict S),real_inner_self_eq_norm_sq]
      at h2
  linarith

theorem hessian_energy_eq_laplacian (φ : SpatialTest S) :
    (∑ i : Fin d, ∑ j : Fin d,
      ‖(φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ i)).derivativeLp
        (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ j)‖^2) =
      ‖∑ i : Fin d, (φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ i)).derivativeLp
        (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,φ.mixed_derivative_norm_sq]

theorem hessian_component_norm_le_laplacian (φ : SpatialTest S) (i j : Fin d) :
    ‖(φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ i)).derivativeLp
      (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ≤
      ‖∑ k : Fin d, (φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ k)).derivativeLp
        (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ k)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← φ.hessian_energy_eq_laplacian]
  let D := fun k l : Fin d => (φ.derivativeTest (EuclideanSpace.basisFun (Fin d) ℝ k)).derivativeLp
    (volume.restrict S) (EuclideanSpace.basisFun (Fin d) ℝ l)
  change ‖D i j‖^2 ≤ ∑ k : Fin d, ∑ l : Fin d, ‖D k l‖^2
  calc
    _ ≤ ∑ l : Fin d, ‖D i l‖^2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg ‖D i l‖) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖D k l‖)
      (Finset.mem_univ i)

end Papers.arxiv_2610_02983.SpatialTest
