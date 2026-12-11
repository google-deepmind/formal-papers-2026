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

public import Papers.arxiv_2610_02983.Spatial.ConvexSupportContraction
public import Papers.arxiv_2610_02983.Spatial.CompactLipschitzSobolev

/-! Actual inward contractions of boundary-zero nodal functions are
compactly supported strictly inside the convex domain and remain genuine H¹. -/
public noncomputable section

open MeasureTheory Set
open scoped NNReal
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem centeredDilation_lipschitz (a : SpatialCoordinates d) (r : ℝ) (hr : r ≠ 0) :
    LipschitzWith ‖r‖₊ (centeredDilation a r hr) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have he : centeredDilation a r hr x - centeredDilation a r hr y = r • (x-y) := by
    change (a+r • (x-a)) - (a+r • (y-a)) = r • (x-y)
    module
  rw [he,norm_smul]
  rfl

theorem contractedFunction_lipschitz (a : SpatialCoordinates d) (r : ℝ) (hr : r ≠ 0)
    {f : SpatialCoordinates d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    LipschitzWith (C*‖r⁻¹‖₊) (contractedFunction a r hr f) :=
  hf.comp (centeredDilation_lipschitz a r⁻¹ (inv_ne_zero hr))

/-- The weak Sobolev jet of the compactly supported Lipschitz function under affine contraction
about a. -/
@[expose]
def contractedSobolevJet (a : SpatialCoordinates d) (r : ℝ) (hr : r ≠ 0)
    {f : SpatialCoordinates d → ℝ} {C : ℝ≥0} (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    WeakSobolevJet d 1 volume Set.univ :=
  compactLipschitzSobolevJet (contractedFunction_lipschitz a r hr hC)
    (contractedFunction_compact a r hr hf)

theorem contractedSobolevJet_value_ae (a : SpatialCoordinates d) (r : ℝ) (hr : r ≠ 0)
    {f : SpatialCoordinates d → ℝ} {C : ℝ≥0} (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    WeakSobolevJet.value (contractedSobolevJet a r hr hC hf)
        =ᵐ[volume] contractedFunction a r hr f := by
  rw [contractedSobolevJet,compactLipschitzSobolevJet_value]
  exact compactLipschitzLp_ae _ _

namespace SimplicialPartition
variable {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)} (M : SimplicialPartition S ι)

omit [Fintype ι] in
theorem nodalFunction_tsupport_subset (f : SpatialCoordinates d → ℝ) :
    tsupport (M.nodalFunction f) ⊆ closure S := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  exact hx (M.nodalFunction_zero_outside f hn)

omit [Fintype ι] in
theorem nodal_contraction_buffer [Finite ι] (hS : IsOpen S) (hconv : Convex ℝ S)
    {a : SpatialCoordinates d} (ha : a ∈ S) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (f : SpatialCoordinates d → ℝ) :
    ∃ δ > (0 : ℝ), Metric.cthickening δ
      (tsupport (contractedFunction a r hr.ne' (M.nodalFunction f))) ⊆ S := by
  let := Fintype.ofFinite ι
  exact contractedFunction_buffer hS hconv ha hr hr1
    (M.nodalFunction_hasCompactSupport f) (M.nodalFunction_tsupport_subset f)

/-- The contracted first-order Sobolev jet of the nodal interpolant on the given fitted mesh. -/
@[expose]
def nodalContractedSobolevJet (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0)
    (a : SpatialCoordinates d) (r : ℝ) (hr : r ≠ 0) : WeakSobolevJet d 1 volume Set.univ :=
  contractedSobolevJet a r hr (M.nodalFunction_lipschitzWith hS hM hB f hf)
    (M.nodalFunction_hasCompactSupport f)

theorem nodalContractedSobolevJet_value_ae (hS : IsOpen S) (hM : M.FaceMatching)
    (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0)
    (a : SpatialCoordinates d) (r : ℝ) (hr : r ≠ 0) :
    WeakSobolevJet.value (M.nodalContractedSobolevJet hS hM hB f hf a r hr) =ᵐ[volume]
      contractedFunction a r hr (M.nodalFunction f) := contractedSobolevJet_value_ae _ _ _ _ _

end SimplicialPartition
end Papers.arxiv_2610_02983
