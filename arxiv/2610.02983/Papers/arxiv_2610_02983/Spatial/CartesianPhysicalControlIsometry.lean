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

public import Papers.arxiv_2610_02983.Spatial.CartesianPhysicalNorms

/-! Exact preservation of the physical control norm under the actual nodal zero extension. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}
attribute [local instance] Classical.propDecidable

theorem cartesianPhysicalControl_adjoint_extension (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (v : CartesianPhysicalControl o δ hδ N ω) :
    (cartesianPhysicalControlExtension o δ hδ N ω).adjoint
      (cartesianPhysicalControlExtension o δ hδ N ω v) = v := by
  rw [cartesianPhysicalControl_adjoint]
  apply PhysicalFiniteSpace.valuesEquiv.injective
  exact cartesianControlRestriction_extension o δ N ω v

theorem cartesianPhysicalControlExtension_norm (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (v : CartesianPhysicalControl o δ hδ N ω) :
    ‖cartesianPhysicalControlExtension o δ hδ N ω v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right,cartesianPhysicalControl_adjoint_extension]

theorem cartesianPhysicalControlExtension_weight (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (σ : SpatialCoordinates d → ℝ)
    (v : CartesianPhysicalControl o δ hδ N ω) :
    cartesianPhysicalStateWeight o δ hδ N σ (cartesianPhysicalControlExtension o δ hδ N ω v) =
      cartesianPhysicalControlExtension o δ hδ N ω (cartesianPhysicalControlWeight o δ hδ N ω σ v)
        := by
  apply PhysicalFiniteSpace.valuesEquiv.injective
  funext a
  change σ (cartesianInteriorPoint o δ N a) *
      (if ha : cartesianInteriorPoint o δ N a ∈ ω then v ⟨a,ha⟩ else 0) =
    (if ha : cartesianInteriorPoint o δ N a ∈ ω then
      σ (cartesianInteriorPoint o δ N a)*v ⟨a,ha⟩ else 0)
  split_ifs <;> simp

theorem cartesianPhysicalControlExtension_seminorm (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (σ : SpatialCoordinates d → ℝ)
    (v : CartesianPhysicalControl o δ hδ N ω) :
    cartesianStateSeminorm o δ hδ N σ (cartesianPhysicalControlExtension o δ hδ N ω v) =
      cartesianControlSeminorm o δ hδ N ω σ v := by
  rw [cartesianStateSeminorm_apply,cartesianControlSeminorm_apply,
    cartesianPhysicalControlExtension_weight,cartesianPhysicalControlExtension_norm]

end Papers.arxiv_2610_02983
