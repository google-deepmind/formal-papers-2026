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

public import Papers.arxiv_2610_02983.Control.ConformingDirichletState
public import Papers.arxiv_2610_02983.Control.P1TensorTestConsistency

/-! The actual full P1 nodal test and its original Dirichlet energy lift. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

namespace SimplicialPartition
variable {ι : Type*} [Fintype ι] [IsFiniteMeasure (volume.restrict S)]

/-- The conforming Galerkin state given by the nodal interpolant of a spatial test function with
Dirichlet boundary values. -/
@[expose]
def testGalerkinState (M : SimplicialPartition S ι) (hS : IsOpen S) (hc : Convex ℝ S)
    (hM : M.FaceMatching) (hB : M.BoundaryFitted) (ψ : SpatialTest S) :
    M.conformingSpace (dirichletSubspace S) :=
  ⟨M.nodalLp hS.measurableSet hM ψ.value,
    M.nodalLp_mem_dirichletConformingSpace hS hc hM hB ψ.value (M.test_nodal_zero_boundary hS ψ)⟩

theorem testGalerkinState_value (M : SimplicialPartition S ι) (hS : IsOpen S) (hc : Convex ℝ S)
    (hM : M.FaceMatching) (hB : M.BoundaryFitted) (ψ : SpatialTest S) :
    (M.testGalerkinState hS hc hM hB ψ : Lp ℝ 2 (volume.restrict S))=
      M.nodalLp hS.measurableSet hM ψ.value := rfl

theorem testGalerkinState_lift (M : SimplicialPartition S ι) (hS : IsOpen S) (hc : Convex ℝ S)
    (hd : 0 < d) (hSb : Bornology.IsBounded S)
    (hM : M.FaceMatching) (hB : M.BoundaryFitted) (ψ : SpatialTest S) :
    dirichletGalerkinState hS hd hSb (M.conformingSpace (dirichletSubspace S))
      (M.conformingSpace_le (dirichletSubspace S)) (M.testGalerkinState hS hc hM hB ψ)=
      M.testDirichletState hS hc hM hB ψ := by
  apply conformingEmbed_injective (dirichletSubspace S) hS (ae_restrict_mem hS.measurableSet)
  change dirichletStateValue S _=dirichletStateValue S _
  rw [dirichletGalerkinState_value,testDirichletState_value]
  rfl

theorem testGalerkinState_finite_lift (M : SimplicialPartition S ι)
    (hS : IsOpen S) (hc : Convex ℝ S) (hd : 0 < d) (hSb : Bornology.IsBounded S)
    (hM : M.FaceMatching) (hB : M.BoundaryFitted)
    {L : Type*} [Fintype L] (ψ : L → SpatialTest S) (c : L → ℝ) :
    dirichletGalerkinState hS hd hSb (M.conformingSpace (dirichletSubspace S))
      (M.conformingSpace_le (dirichletSubspace S)) (∑ l,
        c l • M.testGalerkinState hS hc hM hB (ψ l))=
      ∑ l, c l • M.testDirichletState hS hc hM hB (ψ l) := by
  simp only [map_sum,map_smul,testGalerkinState_lift]

end SimplicialPartition
end Papers.arxiv_2610_02983
