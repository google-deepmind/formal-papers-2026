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

public import Papers.arxiv_2610_02983.Spatial.SimplicialNodalWeakDerivative
public import Papers.arxiv_2610_02983.Spatial.FirstOrderSobolevJet

/-! The boundary-zero nodal interpolant belongs to the actual weak H¹
subspace. H¹₀ as a closure of compactly supported smooth functions remains
a further density/zero-trace obligation. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι) [IsFiniteMeasure (volume.restrict S)]

/-- The first-order weak Sobolev jet on S of the conforming nodal interpolant with zero boundary
vertex values. -/
@[expose]
def nodalSobolevJet (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0) :
    WeakSobolevJet d 1 (volume.restrict S) S :=
  firstOrderJet (M.nodalLp hS.measurableSet hM f) (M.nodalDerivativeLp f)
    (fun i => M.nodalLp_weakDerivative hS hM hB f hf (EuclideanSpace.basisFun (Fin d) ℝ i))

theorem nodalSobolevJet_value (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0) :
    WeakSobolevJet.value (M.nodalSobolevJet hS hM hB f hf) = M.nodalLp hS.measurableSet hM f :=
  firstOrderJet_value _ _ _

theorem nodalLp_mem_sobolev (hS : IsOpen S) (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    (f : SpatialCoordinates d → ℝ)
    (hf : ∀ i k, (M.simplex i).points k ∈ frontier S → f ((M.simplex i).points k) = 0) :
    M.nodalLp hS.measurableSet hM f ∈ sobolevSubspace d 1 (volume.restrict S) S :=
  ⟨M.nodalSobolevJet hS hM hB f hf,M.nodalSobolevJet_value hS hM hB f hf⟩

end Papers.arxiv_2610_02983.SimplicialPartition
