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

public import Papers.arxiv_2610_02983.Weights.IntrinsicSmoothClosure

/-! Realize the original bounded-domain profile on the exact restricted
Lebesgue measure, and verify uniqueness of its interior derivative traces. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem closureDerivative_extension_unique {d k : ℕ} {S : Set (SpatialCoordinates d)}
    {f : SpatialCoordinates d → ℝ}
    {F G : SpatialCoordinates d → (SpatialCoordinates d [×k]→L[ℝ] ℝ)}
    (hF : ContinuousOn F (closure S)) (hG : ContinuousOn G (closure S))
    (heF : EqOn F (iteratedFDeriv ℝ k f) S) (heG : EqOn G (iteratedFDeriv ℝ k f) S) :
    EqOn F G (closure S) :=
  (heF.trans heG.symm).of_subset_closure hF hG subset_closure (Subset.refl _)

/-- The bounded spatial profile of a function smooth on the closure of a bounded domain. -/
@[expose] def SpatialProfile.ofSmoothOnClosure {d : ℕ} {S : Set (SpatialCoordinates d)}
    {ρ : SpatialCoordinates d → ℝ} (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
    (hρ : SmoothOnClosure ρ S) : SpatialProfile (volume.restrict S) :=
  SpatialProfile.ofContinuousOn ρ hρ.1 hbounded.isCompact_closure
    ((ae_restrict_mem hS.measurableSet).mono fun _ hx => subset_closure hx)

theorem SpatialProfile.ofSmoothOnClosure_value {d : ℕ} {S : Set (SpatialCoordinates d)}
    {ρ : SpatialCoordinates d → ℝ} (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
    (hρ : SmoothOnClosure ρ S) : (SpatialProfile.ofSmoothOnClosure hS hbounded hρ).value = ρ := rfl

end Papers.arxiv_2610_02983
