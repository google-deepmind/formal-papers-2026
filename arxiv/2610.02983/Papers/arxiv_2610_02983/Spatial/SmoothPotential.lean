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

public import Papers.arxiv_2610_02983.Spatial.RawPotentialHeat
public import Papers.arxiv_2610_02983.Weights.IntrinsicSmoothClosure
public import Papers.arxiv_2610_02983.Weights.SpatialDerivatives

/-! Realizing the potential of Remark A.1 from smoothness on the closure. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The actual multiplication potential of a function smooth up to the boundary of a bounded
open set, using the uniform bound furnished by continuity on its compact closure. -/
@[expose] def smoothClosurePotential (hS : IsOpen S) (hSbdd : Bornology.IsBounded S)
    (f : SpatialCoordinates d → ℝ) (hf : SmoothOnClosure f S) :
    BoundedMultiplier (volume.restrict S) := by
  have hmem : ∀ᵐ x ∂volume.restrict S, x ∈ closure S :=
    (ae_restrict_mem hS.measurableSet).mono fun _ hx ↦ subset_closure hx
  let ρ := SpatialProfile.ofContinuousOn f hf.1 hSbdd.isCompact_closure hmem
  exact ⟨ρ.value, ρ.measurable, ρ.bound, ρ.bound_nonneg, ρ.bounded⟩

/-- The bounded potential represents the original function at every point. -/
theorem smoothClosurePotential_value (hS : IsOpen S) (hSbdd : Bornology.IsBounded S)
    (f : SpatialCoordinates d → ℝ) (hf : SmoothOnClosure f S) :
    (smoothClosurePotential hS hSbdd f hf).value = f := rfl

/-- Nonnegativity on the open domain supplies the nonnegative multiplier in the graph and
continuous Carleman estimates. -/
theorem smoothClosurePotential_nonnegative (hS : IsOpen S) (hSbdd : Bornology.IsBounded S)
    (f : SpatialCoordinates d → ℝ) (hf : SmoothOnClosure f S) (hpos : ∀ x ∈ S, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict S, 0 ≤ (smoothClosurePotential hS hSbdd f hf).value x :=
  (ae_restrict_mem hS.measurableSet).mono fun x hx ↦ hpos x hx

end Papers.arxiv_2610_02983
