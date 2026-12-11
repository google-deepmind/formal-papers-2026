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

public import Papers.arxiv_2610_02983.Spatial.SimplicialIntegrals
public import Papers.arxiv_2610_02983.Spatial.SimplicialNodalDerivative
public import Papers.arxiv_2610_02983.Weights.SquaredCellGradient

/-! The actual global nodal product residual restricts to the local residual,
including the true derivative almost everywhere off the mesh skeleton. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} {S : Set (SpatialCoordinates d)} (M : SimplicialPartition S ι)

theorem integrable_of_cells [Finite ι] {F : Type*} [NormedAddCommGroup F]
    (f : SpatialCoordinates d → F) (hf : ∀ i, IntegrableOn f (M.cell i)) :
    IntegrableOn f S := by
  let := Fintype.ofFinite ι
  exact (integrableOn_finite_iUnion.mpr hf).mono_set M.cover

/-- The pointwise difference between w times the nodal interpolant of f and the nodal
interpolant of the product wf. -/
@[expose] def nodalProductResidual (w f : SpatialCoordinates d → ℝ) : SpatialCoordinates d → ℝ :=
  fun x => w x*M.nodalFunction f x-M.nodalFunction (fun y => w y*f y) x

theorem localNodal_weighted_interpolant (w f : SpatialCoordinates d → ℝ) (i : ι) :
    simplexNodalInterpolant (M.simplex i)
      (fun k => w ((M.simplex i).points k)*M.localNodal f i ((M.simplex i).points k)) =
      M.localNodal (fun y => w y*f y) i := by
  simp only [M.localNodal_vertex]
  rfl

theorem nodalProductResidual_on_cell (hM : M.FaceMatching)
    (w f : SpatialCoordinates d → ℝ) (i : ι) {x : SpatialCoordinates d} (hx : x ∈ M.cell i) :
    M.nodalProductResidual w f x = w x*M.localNodal f i x-
      simplexNodalInterpolant (M.simplex i)
        (fun k => w ((M.simplex i).points k)*M.localNodal f i ((M.simplex i).points k)) x := by
  rw [nodalProductResidual,M.nodalFunction_on_cell hM f i hx,
    M.nodalFunction_on_cell hM (fun y => w y*f y) i hx,M.localNodal_weighted_interpolant]

theorem nodalProductResidual_fderiv_ae (hM : M.FaceMatching)
    (w f : SpatialCoordinates d → ℝ) (i : ι) :
    ∀ᵐ x ∂volume.restrict (M.cell i),
      fderiv ℝ (M.nodalProductResidual w f) x =
      fderiv ℝ (fun y => w y*M.localNodal f i y-
        simplexNodalInterpolant (M.simplex i)
          (fun k => w ((M.simplex i).points k)*M.localNodal f i ((M.simplex i).points k)) y) x := by
  rw [Measure.restrict_congr_set (simplexCell_ae_interior (M.simplex i))]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset] with y hy
  exact M.nodalProductResidual_on_cell hM w f i hy

theorem nodalFunction_fderiv_on_cell_ae (hM : M.FaceMatching)
    (f : SpatialCoordinates d → ℝ) (i : ι) :
    ∀ᵐ x ∂volume.restrict (M.cell i),
      fderiv ℝ (M.nodalFunction f) x = fderiv ℝ (M.localNodal f i) x := by
  rw [Measure.restrict_congr_set (simplexCell_ae_interior (M.simplex i))]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [(M.nodalFunction_hasFDerivAt_on_interior hM f i hx).fderiv,
    (M.localNodal_hasFDerivAt f i x).fderiv]

end Papers.arxiv_2610_02983.SimplicialPartition
