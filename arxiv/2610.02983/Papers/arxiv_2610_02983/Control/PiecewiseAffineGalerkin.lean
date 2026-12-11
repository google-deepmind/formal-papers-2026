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

public import Papers.arxiv_2610_02983.Spatial.PiecewiseAffinePartition
public import Papers.arxiv_2610_02983.Control.GalerkinStiffness

/-! The actual finite dimensional conforming piecewise affine space supplies
the Galerkin stiffness. It does not assert mesh approximation or a particular
Dirichlet realization of the variational space. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasure ν]
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} {hS : IsOpen S} {hν : ∀ᵐ x ∂ν, x ∈ S}
  (a : OriginalForm (m := m) hS hν)
  {ι : Type*} [Fintype ι] (K : ι → Set (SpatialCoordinates d))
  (hK : ∀ i, MeasurableSet (K i)) (R : ℝ)
  (hR : ∀ i, ∀ᵐ x ∂ν, x ∈ K i → ‖x‖ ≤ R)

/-- This is the intersection with the actual variational subspace, not an
arbitrary finite dimensional state space supplied by the caller. -/
abbrev affineGalerkinSpace := conformingPiecewiseAffineSpace K hK R hR a.V

/-- The stiffness operator of the original form restricted to the conforming piecewise affine
Galerkin space. -/
@[expose]
def affineGalerkinStiffness : affineGalerkinSpace a K hK R hR →L[ℝ] affineGalerkinSpace a K hK R hR
    :=
  galerkinStiffness a (affineGalerkinSpace a K hK R hR)
    (conformingPiecewiseAffineSpace_le K hK R hR a.V)

theorem affineGalerkinStiffness_pairing (x y : affineGalerkinSpace a K hK R hR) :
    inner ℝ (affineGalerkinStiffness a K hK R hR x) y =
      a.scalarForm (Submodule.inclusion (conformingPiecewiseAffineSpace_le K hK R hR a.V) x)
        (Submodule.inclusion (conformingPiecewiseAffineSpace_le K hK R hR a.V) y) :=
  galerkinStiffness_form a _ _ x y

theorem affineGalerkinStiffness_symmetric :
    (affineGalerkinStiffness a K hK R hR).toLinearMap.IsSymmetric :=
  galerkinStiffness_symmetric a _ _

theorem affineGalerkinStiffness_nonneg (x : affineGalerkinSpace a K hK R hR) :
    0 ≤ inner ℝ (affineGalerkinStiffness a K hK R hR x) x :=
  galerkinStiffness_nonneg a _ _ x

omit [IsLocallyFiniteMeasure ν] in
theorem affineGalerkinSpace_membership
    (hpartition : ∀ᵐ x ∂ν, ∃ i, x ∈ K i ∧ ∀ j, x ∈ K j → j = i)
    (u : Lp ℝ 2 ν) :
    u ∈ affineGalerkinSpace a K hK R hR ↔
      u ∈ a.V ∧ ∀ i, ∃ c : Fin (d+1) → ℝ, ∀ᵐ x ∂ν, x ∈ K i →
        u x = c 0+∑ j : Fin d, c j.succ*x j :=
  mem_conformingPiecewiseAffineSpace_iff K hK R hR hpartition a.V u

end Papers.arxiv_2610_02983.Physical
