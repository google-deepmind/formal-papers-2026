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

public import Papers.arxiv_2610_02983.Spatial.NodalWeightedNorm

/-! An actual bounded reciprocal multiplier for each of the four original weights. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)

/-- The reciprocal graded multiplier built from reciprocal cell sizes and the inverse
exponential weight. -/
@[expose]
def gradedReciprocalWeight (inverseSize : Bool) (ℓ : ι → ℝ)
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight) (τ t η : ℝ) :
    BoundedMultiplier (volume.restrict S) :=
  M.gradedWeight inverseSize (fun i => (ℓ i)⁻¹) ((ρ.scaled (-η)).multiplier w (-τ) t)

theorem gradedReciprocalWeight_product_cell (hS : IsOpen S) (hc : Convex ℝ S)
    (inverseSize : Bool) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight) (τ t η : ℝ) (i : ι) :
    ∀ᵐ x ∂volume.restrict (M.cell i),
      (M.gradedWeight inverseSize ℓ ((ρ.scaled η).multiplier w τ t)).value x *
        (M.gradedReciprocalWeight inverseSize ℓ ρ w τ t η).value x = 1 := by
  filter_upwards [M.gradedWeight_on_cell hS hc inverseSize ℓ ((ρ.scaled η).multiplier w τ t) i,
    M.gradedWeight_on_cell hS hc inverseSize (fun j => (ℓ j)⁻¹)
      ((ρ.scaled (-η)).multiplier w (-τ) t) i] with x hx hy
  change _ * (M.gradedWeight inverseSize (fun j => (ℓ j)⁻¹)
    ((ρ.scaled (-η)).multiplier w (-τ) t)).value x = _
  rw [hx,hy,ρ.scaled_multiplier_inverse_value]
  have hσ := (ρ.scaled_multiplier_pos η w τ t x).ne'
  have hl := (hℓ i).ne'
  cases inverseSize <;> simp [hσ,hl,mul_left_comm]

theorem gradedReciprocalWeight_product (hS : IsOpen S) (hc : Convex ℝ S)
    (inverseSize : Bool) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight) (τ t η : ℝ) :
    ∀ᵐ x ∂volume.restrict S,
      (M.gradedWeight inverseSize ℓ ((ρ.scaled η).multiplier w τ t)).value x *
        (M.gradedReciprocalWeight inverseSize ℓ ρ w τ t η).value x = 1 :=
  M.ae_of_cells hS hc (M.gradedReciprocalWeight_product_cell hS hc inverseSize ℓ hℓ ρ w τ t η)

theorem gradedReciprocalWeight_cell_bound (hS : IsOpen S) (hc : Convex ℝ S)
    (inverseSize : Bool) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight) (τ t η : ℝ)
    {a θ : ℝ} (ha : 0 < a) (i : ι)
    (hb : ∀ᵐ x ∂volume.restrict (M.cell i), a ≤ θ *
      |(M.gradedWeight inverseSize ℓ ((ρ.scaled η).multiplier w τ t)).value x|) :
    ∀ᵐ x ∂volume.restrict (M.cell i),
      |(M.gradedReciprocalWeight inverseSize ℓ ρ w τ t η).value x| ≤ θ/a := by
  filter_upwards [M.gradedReciprocalWeight_product_cell hS hc inverseSize ℓ hℓ ρ w τ t η i,hb]
    with x hx hb
  apply (le_div_iff₀ ha).mpr
  have he : |(M.gradedWeight inverseSize ℓ ((ρ.scaled η).multiplier w τ t)).value x| *
      |(M.gradedReciprocalWeight inverseSize ℓ ρ w τ t η).value x| = 1 := by
    rw [← abs_mul,hx,abs_one]
  have hh := mul_le_mul_of_nonneg_right hb
    (abs_nonneg ((M.gradedReciprocalWeight inverseSize ℓ ρ w τ t η).value x))
  rw [mul_assoc,he,mul_one] at hh
  simpa only [mul_comm a] using hh

end Papers.arxiv_2610_02983.SimplicialPartition
