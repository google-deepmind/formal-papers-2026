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

public import Papers.arxiv_2610_02983.Spatial.SimplicialGlobalDerivative
public import Papers.arxiv_2610_02983.Spatial.LipschitzGlobalSobolev

/-! The actual zero extension of the boundary-zero nodal function belongs
to H¹ of the whole Euclidean space. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)

/-- The global first-order Sobolev jet of the zero-extended nodal interpolant when the boundary
vertex values vanish. -/
@[expose]
def nodalGlobalSobolevJet (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0) :
    WeakSobolevJet d 1 volume Set.univ := by
  apply lipschitzGlobalJet (M.nodalFunction_lipschitzWith hS hM hB f hf)
    (M.nodalGlobalLp hS hM hB f hf) (M.nodalGlobalDerivativeLp f) (M.nodalGlobalLp_ae hS hM hB f hf)
  filter_upwards [M.nodalGlobalDerivativeLp_ae f,M.nodalFunction_hasFDerivAt_global_ae hM f]
      with x hx hd
  rwa [hx]

theorem nodalGlobalSobolevJet_value (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0) :
    WeakSobolevJet.value (M.nodalGlobalSobolevJet hS hM hB f hf) = M.nodalGlobalLp hS hM hB f hf :=
  lipschitzGlobalJet_value _ _ _ _ _

theorem nodalGlobalLp_mem_sobolev (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0) :
    M.nodalGlobalLp hS hM hB f hf ∈ sobolevSubspace d 1 volume Set.univ :=
  ⟨M.nodalGlobalSobolevJet hS hM hB f hf,M.nodalGlobalSobolevJet_value hS hM hB f hf⟩

end Papers.arxiv_2610_02983.SimplicialPartition
