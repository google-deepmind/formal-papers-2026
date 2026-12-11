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

public import Papers.arxiv_2610_02983.Control.PotentialGalerkin
public import Papers.arxiv_2610_02983.Weights.DirichletAllowedData

/-! The weighted form and commutator estimates for an integrated nonnegative spatial potential. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983

variable {d : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  [IsLocallyFiniteMeasure ν] {S : Set (SpatialCoordinates d)} (hS : IsOpen S)
  (hν : ∀ᵐ x ∂ν, x ∈ S) {V D : Submodule ℝ (Lp ℝ 2 ν)}
  (hV : V ≤ sobolevSubspace d 1 ν S) (hD : D ≤ sobolevSubspace d 2 ν S)
  (a : V → V → ℝ) (A : D →ₗ[ℝ] Lp ℝ 2 ν) (b : BoundedMultiplier ν)
  (hb : ∀ᵐ x ∂ν, 0 ≤ b.value x)

private theorem weighted_value_bound {q : ℝ} (hq : 1 ≤ q) (σ : BoundedMultiplier ν) (v : V) :
    ‖σ.map (v : Lp ℝ 2 ν)‖ ≤ conformingWeightedNorm hS hν hV q σ v := by
  have H := conformingWeightedNorm_value hS hν hV (zero_le_one.trans hq) σ v
  rw [pow_one] at H
  exact ((le_mul_of_one_le_left (norm_nonneg _) hq).trans H)

private theorem potential_weighted_upper (ρ : SpatialProfile ν) (w : TimeWeight) (τ t : ℝ)
    (u v : V) :
    |inner ℝ (b.map (u : Lp ℝ 2 ν)) (v : Lp ℝ 2 ν)| ≤
      b.bound * conformingWeightedNorm hS hν hV (w.q t) (ρ.multiplier w τ t) u *
        conformingWeightedNorm hS hν hV (w.q t) (ρ.neg.multiplier w (-τ) t) v := by
  let σ := ρ.multiplier w τ t
  let ξ := ρ.neg.multiplier w (-τ) t
  have hinv := Filter.Eventually.of_forall (f := ae ν) (ρ.multiplier_inverse w τ t)
  rw [← σ.inner_inverse ξ hinv, ← σ.map_map_comm b]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · exact (b.seminorm_le _).trans (mul_le_mul_of_nonneg_left
      (weighted_value_bound hS hν hV (w.lower t) σ u) b.bound_nonneg)
  · exact weighted_value_bound hS hν hV (w.lower t) ξ v
  · exact mul_nonneg b.bound_nonneg (conformingWeightedNorm_nonneg ..)

omit [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν] in
private theorem potential_conjugated_commutator (σ ξ : BoundedMultiplier ν)
    (hσ : ∀ v : D, σ.map (v : Lp ℝ 2 ν) ∈ D) (hξ : ∀ v : D, ξ.map (v : Lp ℝ 2 ν) ∈ D)
    (v : D) :
    conjugatedCommutator (A + b.linearMap.comp D.subtype) σ ξ hσ hξ v =
      conjugatedCommutator A σ ξ hσ hξ v := by
  let z := conformingWeight ξ hξ v
  change (A (conformingWeight σ hσ z) + b.map (σ.map (z : Lp ℝ 2 ν))) -
    σ.map (A z + b.map (z : Lp ℝ 2 ν)) = A (conformingWeight σ hσ z) - σ.map (A z)
  rw [σ.map_add, σ.map_map_comm b]
  abel

include hb in
private theorem potential_allowed_same_domain (ρ : SpatialProfile ν) (w : TimeWeight)
    (c C K τStar : ℝ) (H : Section3.AllowedFamily hS hν hV hD a A ρ w c C K τStar) :
    Section3.AllowedFamily hS hν hV hD
      (fun u v ↦ a u v + inner ℝ (b.map (u : Lp ℝ 2 ν)) (v : Lp ℝ 2 ν))
      (A + b.linearMap.comp D.subtype) ρ w c (C + b.bound) K τStar := by
  constructor
  · intro e τ hτ
    let old := H.data e τ hτ
    refine ⟨old.form_preserving, old.domain_preserving, old.inverse_preserving, ?_, ?_⟩
    · intro t v
      let σ := (ρ.signed e).multiplier w τ t
      have pos : 0 ≤ inner ℝ (b.map (v : Lp ℝ 2 ν)) (σ.map (σ.map (v : Lp ℝ 2 ν))) := by
        rw [← σ.inner_map_left, ← σ.map_map_comm b]
        exact b.map_inner_nonnegative hb _
      exact ((sub_le_sub_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b.bound_nonneg)
        (sq_nonneg _)) _).trans (old.coercive t v)).trans (le_add_of_nonneg_right pos)
    · intro t v
      simpa only [allowedCommutatorPath, potential_conjugated_commutator]
        using old.commutator t v
  · intro e τ hτ t v z
    exact (abs_add_le ..).trans ((add_le_add (H.upper e τ hτ t v z)
      (potential_weighted_upper hS hν hV b (ρ.signed e) w τ t v z)).trans_eq (by ring))

private theorem transport_allowed_family {D' : Submodule ℝ (Lp ℝ 2 ν)}
    (heq : D' = D) (A' : D' →ₗ[ℝ] Lp ℝ 2 ν)
    (hA : ∀ z : D', A' z = A ⟨z, heq ▸ z.property⟩)
    (hD' : D' ≤ sobolevSubspace d 2 ν S)
    (ρ : SpatialProfile ν) (w : TimeWeight) (c C K τStar : ℝ)
    (H : Section3.AllowedFamily hS hν hV hD a A ρ w c C K τStar) :
    Section3.AllowedFamily hS hν hV hD' a A' ρ w c C K τStar := by
  subst D'
  have hop : A' = A := LinearMap.ext hA
  rwa [hop]

end Papers.arxiv_2610_02983

namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hSbdd : Bornology.IsBounded S) (b : BoundedMultiplier (volume.restrict S))
  (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x)

/-- The actual positive-potential form satisfies A2 and A3 for every signed allowed weight.
Multiplication contributes no commutator, and the upper-form constant grows by at most
the essential bound of the potential. -/
theorem positive_potential_allowed_family_uniform (ρ : SpatialProfile (volume.restrict S))
    (hρ : SmoothOnClosure ρ.value S) :
    let Q := positivePotentialOriginalForm hS hd hSbdd b hb
    ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
      ∀ (hD : Q.model.domain ≤ sobolevSubspace d 2 (volume.restrict S) S)
        (w : TimeWeight) (τStar : ℝ), Section3.AllowedFamily hS
          (ae_restrict_mem hS.measurableSet) Q.sobolev hD Q.scalarForm Q.model.operator
          ρ w (1/2) C K τStar := by
  let A := boundedDirichletOriginalForm hS hd hSbdd
  let Q := positivePotentialOriginalForm hS hd hSbdd b hb
  have heq : Q.model.domain = A.model.domain := positivePotentialOriginalForm_domain _ _ _ _ _
  obtain ⟨C, K, hC, hK, family⟩ := dirichlet_allowed_family_uniform hS hd hSbdd ρ hρ
  refine ⟨C + b.bound, K, hC.trans (le_add_of_nonneg_right b.bound_nonneg), hK, ?_⟩
  intro hD w τStar
  have hDo : A.model.domain ≤ sobolevSubspace d 2 (volume.restrict S) S := heq ▸ hD
  have old := family hDo w τStar
  have plus := potential_allowed_same_domain hS (ae_restrict_mem hS.measurableSet)
    A.sobolev hDo A.scalarForm A.model.operator b hb ρ w (1/2) C K τStar old
  have scalar : Q.scalarForm = fun u v ↦ A.scalarForm u v +
      inner ℝ (b.map (u : Lp ℝ 2 (volume.restrict S))) (v : Lp ℝ 2 (volume.restrict S)) :=
    funext fun u ↦ funext fun v ↦ positivePotentialOriginalForm_scalar _ _ _ _ _ u v
  change Section3.AllowedFamily hS _ A.sobolev hD Q.scalarForm Q.model.operator _ _ _ _ _ _
  rw [scalar]
  exact transport_allowed_family hS _ A.sobolev hDo _ _ heq Q.model.operator
    (positivePotentialOriginalForm_operator hS hd hSbdd b hb) hD ρ w (1/2)
    (C + b.bound) K τStar plus

end Papers.arxiv_2610_02983
