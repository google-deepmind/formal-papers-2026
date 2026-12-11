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

public import Papers.arxiv_2610_02983.Spatial.SmoothH2NodalGradient
public import Papers.arxiv_2610_02983.Spatial.SimplexH2ValueLimit

/-! Convergence of actual node values determines the true affine nodal
derivative. Full first-order Euclidean fiber norms retain every coordinate. -/
public noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem simplexNodal_affineDerivative_eq (T : Affine.Simplex ℝ (SpatialCoordinates d) d)
    (c : Fin (d + 1) → ℝ) :
    affineScalarDerivative (simplexNodalInterpolant T c)=simplexNodalDerivativeLinear T c :=
  (affineScalar_hasFDerivAt _ 0).unique (simplexNodalInterpolant_hasFDerivAt T c 0)

theorem simplexNodalDerivative_tendsto (T : Affine.Simplex ℝ (SpatialCoordinates d) d)
    {f : SpatialCoordinates d → ℝ} {F : ℕ → SpatialCoordinates d → ℝ}
    (h : ∀ i, Tendsto (fun n => F n (T.points i)) atTop (𝓝 (f (T.points i)))) :
    Tendsto (fun n => affineScalarDerivative (simplexNodalInterpolant T (fun i => F n
        (T.points i)))) atTop
      (𝓝 (affineScalarDerivative (simplexNodalInterpolant T (fun i => f (T.points i))))) := by
  simp only [simplexNodal_affineDerivative_eq]
  exact (simplexNodalDerivativeLinear T).continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr h)

theorem firstDerivativeFiber_norm_sq (w : DerivativeFiber d 1) :
    ‖w‖^2=∑ i : Fin d, (w (Sym.cons i Sym.nil))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Equiv.sum_comp Sym.oneEquiv (fun α : Sym (Fin d) 1 => (w α)^2)).symm

theorem firstDerivativeFiber_sub_norm_sq (w : DerivativeFiber d 1)
    (A : SpatialCoordinates d →L[ℝ] ℝ) :
    ‖w-derivativeOneFiber A‖^2=
      ∑ i : Fin d, (w (Sym.cons i Sym.nil)-A (EuclideanSpace.basisFun (Fin d) ℝ i))^2 := by
  rw [firstDerivativeFiber_norm_sq]
  apply Finset.sum_congr rfl
  intro i _
  rfl

end Papers.arxiv_2610_02983
