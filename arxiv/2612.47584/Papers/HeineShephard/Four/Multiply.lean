/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Four.LiftCone

/-!
# Multiplication by a power of an existing variable

The opening construction of §4.2 adds a complementary unit cube to the
distinguished body. The degree of this variable in the input is unrestricted.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Papers.HeineShephard.VolumePolynomials.QuadraticLift

variable {n d k : ℕ}

private theorem complementary_sum (A : Body d) (B : Body k) :
    ((mapBody (ContinuousLinearMap.inl ℝ (Space d) (Space k)) A +
      mapBody (ContinuousLinearMap.inr ℝ (Space d) (Space k)) B :
        ConvexBody (Space d × Space k)) : Set (Space d × Space k)) =
        (A : Set (Space d)) ×ˢ (B : Set (Space k)) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, h⟩
    change (p, (0 : Space k)) + ((0 : Space d), q) = (x, y) at h
    rw [← h]
    simp [hp, hq]
  · rintro ⟨hx, hy⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, Prod.ext (add_zero _) (zero_add _)⟩

/-- Adding a complementary cube realizes multiplication by the weight to the power k. -/
theorem Represented.multiply {f : ℝ → (Fin n → ℝ) → ℝ} (h : Represented d f) (k : ℕ) :
    Represented (d + k) (fun x t => x ^ k * f x t) := by
  by_cases hk : k = 0
  · subst k
    simpa using h
  obtain ⟨A, L, hL⟩ := h
  let i := ContinuousLinearMap.inl ℝ (Space d) (Space k)
  let j := ContinuousLinearMap.inr ℝ (Space d) (Space k)
  refine of_product (by omega) (by simp [finrank_prod, Space])
    (mapBody i A + mapBody j (unitCube k)) (fun l => mapBody i (L l))
    (show (0 : ℝ) < 1 from one_pos) ?_
  intro t ht x hx
  have he : (∑ l, t l • mapBody i (L l)) = mapBody i (weightedSum L t) := by
    have hsum : mapBody i (weightedSum L t) = ∑ l, mapBody i (t l • L l) :=
      map_sum (mapBodyHom i) _ _
    simpa only [mapBody_smul] using hsum.symm
  rw [he, smul_add, add_right_comm, ← mapBody_smul, ← mapBody_add, ← mapBody_smul,
    complementary_sum, Measure.volume_eq_prod, measureReal_prod_prod]
  change bodyVolume (x • A + weightedSum L t) * bodyVolume (x • unitCube k) = _
  rw [bodyVolume_smul _ hx, bodyVolume_unitCube, hL t ht x hx, one_mul, mul_one, mul_comm]

end Papers.HeineShephard.VolumePolynomials.QuadraticLift

end

end
