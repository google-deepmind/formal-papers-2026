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

public import Papers.arxiv_2610_02983.Spatial.FullConformingNodal
public import Papers.arxiv_2610_02983.Spatial.UniformNodalProjection

/-! The original weighted L² projection estimate on the full H¹₀ piecewise
affine space. Nodal representation and boundary values are supplied internally. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem allowed_weight_full_projection
    {d : ℕ} {S : Set (SpatialCoordinates d)} [IsFiniteMeasure (volume.restrict S)]
    (hS : IsOpen S) (hc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (ρ : SpatialProfile (volume.restrict S)) (hρ : ContDiffOn ℝ 1 ρ.value (closure S))
    (γ : ℝ) (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit d) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∃ C > (0:ℝ),
    ∀ (ι : Type*) [Fintype ι] (M : SimplicialPartition S ι),
    M.FaceMatching → M.BoundaryFitted →
    ∀ (ℓ : ι → ℝ), (∀ i, 0 < ℓ i) →
      (∀ i j, M.VertexNeighbors i j → ℓ j ≤ γ*ℓ i) →
    ∀ (w : TimeWeight), M.maxDiameter*w.max ≤ δ →
    ∀ (τ t η : ℝ), |η|=1 → ∀ (inverseSize : Bool),
    ∀ (u : Lp ℝ 2 (volume.restrict S)),
    (M.gradedWeight inverseSize ℓ ((ρ.scaled η).multiplier w τ t)).seminorm
      ((M.conformingSpace (dirichletSubspace S)).orthogonalProjectionOnto u :
        Lp ℝ 2 (volume.restrict S)) ≤
      C*(M.gradedWeight inverseSize ℓ ((ρ.scaled η).multiplier w τ t)).seminorm u := by
  obtain ⟨δ,hδ,hd,C,hC,hbound⟩ :=
    allowed_weight_projection_of_nodal_representation hS hc hcompact ρ hρ γ hγ hΓ
  refine ⟨δ,hδ,hd,C,hC,?_⟩
  intro ι _ M hM hB ℓ hℓ hg w hm τ t η hη inverseSize u
  obtain ⟨f,hf,hproj⟩ := M.conforming_dirichlet_nodal_representation hS hc hM
    ((M.conformingSpace (dirichletSubspace S)).orthogonalProjectionOnto u)
    ((M.conformingSpace (dirichletSubspace S)).orthogonalProjectionOnto u).property
  exact hbound ι M hM hB ℓ hℓ hg w hm τ t η hη inverseSize u f hf hproj

end Papers.arxiv_2610_02983
