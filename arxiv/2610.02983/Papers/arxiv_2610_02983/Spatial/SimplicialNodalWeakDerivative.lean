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

public import Papers.arxiv_2610_02983.Spatial.SimplicialNodalLipschitz
public import Papers.arxiv_2610_02983.Spatial.LipschitzWeakDerivative

/-! The concrete nodal interpolant has the actual piecewise constant gradient
as its distributional derivative in every direction. Boundary-zero data
allow the global Lipschitz zero extension used in the proof. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι) [IsFiniteMeasure (volume.restrict S)]

/-- The L² directional derivative of the nodal interpolant obtained by evaluating its derivative
field on `e`. -/
@[expose]
def nodalDirectionalLp (f : SpatialCoordinates d → ℝ) (e : SpatialCoordinates d) :
    Lp ℝ 2 (volume.restrict S) :=
  (OperatorMultiplier.const (ContinuousLinearMap.apply ℝ ℝ e)).map (M.nodalDerivativeLp f)

theorem nodalDirectionalLp_ae (f : SpatialCoordinates d → ℝ) (e : SpatialCoordinates d) :
    M.nodalDirectionalLp f e =ᵐ[volume.restrict S] (fun x => M.nodalDerivativeFunction f x e) := by
  filter_upwards [OperatorMultiplier.const_map_ae (ContinuousLinearMap.apply ℝ ℝ e)
    (M.nodalDerivativeLp f),M.nodalDerivativeLp_ae f] with x h1 h2
  exact h1.trans (congrArg (fun L : SpatialCoordinates d →L[ℝ] ℝ => L e) h2)

theorem nodalLp_weakDerivative (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0)
    (e : SpatialCoordinates d) :
    IsWeakSpatialDerivative (volume.restrict S) S e
      (M.nodalLp hS.measurableSet hM f) (M.nodalDirectionalLp f e) := by
  apply weakSpatialDerivative_of_lipschitz (M.nodalFunction_lipschitzWith hS hM hB f hf) e
    _ _ (M.nodalLp_ae hS.measurableSet hM f)
  filter_upwards [M.nodalDirectionalLp_ae f e,M.nodalFunction_hasFDerivAt_ae hS.measurableSet hM f]
      with x hv hx
  exact hv.trans (hx.hasLineDerivAt e).lineDeriv.symm

end Papers.arxiv_2610_02983.SimplicialPartition
