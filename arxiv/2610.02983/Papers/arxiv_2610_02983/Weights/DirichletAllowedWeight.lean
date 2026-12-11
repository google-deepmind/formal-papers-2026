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

public import Papers.arxiv_2610_02983.Spatial.DirichletWeakProduct
public import Papers.arxiv_2610_02983.Weights.SpatialComparison

/-! The original smooth-on-closure allowed weights preserve the full H¹₀
space. No exterior smooth extension or nodal representation is assumed. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem allowed_multiplier_boundedSmooth (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
    (ρ : SpatialProfile (volume.restrict S)) (hρ : SmoothOnClosure ρ.value S)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) :
    BoundedSmoothOn ((ρ.scaled η).multiplier w τ t).value S := by
  have hb := (hρ.boundedSmoothOn hbounded).allowedWeight hS (w.lower t) τ η hη
  have he : ((ρ.scaled η).multiplier w τ t).value =
      (fun x => (w.q t)^τ*Real.exp (w.q t*(η*ρ.value x))) := by
    funext x
    change (w.q t)^τ*Real.exp ((η*ρ.value x)*w.q t) = _
    rw [mul_comm (η*ρ.value x) (w.q t)]
  rw [he]
  exact hb

theorem allowed_weight_mem_dirichlet (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
    (ρ : SpatialProfile (volume.restrict S)) (hρ : SmoothOnClosure ρ.value S)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1)
    (u : Lp ℝ 2 (volume.restrict S)) (hu : u ∈ dirichletSubspace S) :
    ((ρ.scaled η).multiplier w τ t).map u ∈ dirichletSubspace S :=
  boundedSmooth_map_mem_dirichlet hS _ (allowed_multiplier_boundedSmooth hS hbounded ρ hρ w τ t η
      hη) u hu

theorem allowed_squared_residual_mem_dirichlet (hS : IsOpen S) (hbounded : Bornology.IsBounded S)
    (ρ : SpatialProfile (volume.restrict S)) (hρ : SmoothOnClosure ρ.value S)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1)
    (u I : Lp ℝ 2 (volume.restrict S)) (hu : u ∈ dirichletSubspace S) (hI : I ∈ dirichletSubspace S)
    (e : WeakSobolevJet d 1 (volume.restrict S) S)
    (he : WeakSobolevJet.value e =
      (((ρ.scaled η).multiplier w τ t).mul ((ρ.scaled η).multiplier w τ t)).map u - I) :
    e ∈ dirichletJetSpace S := by
  apply (mem_dirichletJetSpace_iff S hS e).mpr
  rw [he,BoundedMultiplier.mul_map]
  exact (dirichletSubspace S).sub_mem
    (allowed_weight_mem_dirichlet hS hbounded ρ hρ w τ t η hη _
      (allowed_weight_mem_dirichlet hS hbounded ρ hρ w τ t η hη u hu)) hI

end Papers.arxiv_2610_02983
