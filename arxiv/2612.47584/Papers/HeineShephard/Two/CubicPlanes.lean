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

public import Papers.HeineShephard.VolumePolynomial.ClosedVolumeLocus
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates

/-!
# The ternary cubic example following Lemma 2.2

The six mixed terms with a repeated index suffice. No condition on
the coefficient of xyz is needed beyond realizability.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials

open Set
open scoped Pointwise

/-- Without pure cubes, the six mixed terms of type x²y force three
planes, any two of whose direction spaces span the ambient space. -/
theorem cubic_planes {K : Fin 3 → Body 3} {c : Coefficients 3 3} (h : Realizes K c)
    (hp : ∀ i, ∀ α : MultiIndex 3 3, (α.val i : ℕ) = 3 → c α = 0)
    (hm : ∀ i j, i ≠ j → ∃ α : MultiIndex 3 3,
      (α.val i : ℕ) = 2 ∧ (α.val j : ℕ) = 1 ∧ c α ≠ 0) :
    (∀ i, affineDimension (K i) = 2) ∧
      ∀ i j, i ≠ j →
        vectorSpan ℝ (K i : Set (Space 3)) ⊔ vectorSpan ℝ (K j : Set (Space 3)) = ⊤ := by
  constructor
  · intro i
    have hu (β : MultiIndex 3 3) (hβ : c β ≠ 0) : partialExponent {i} β ≤ 2 := by
      have ht := (β.val i).isLt
      have hz := mt (hp i β) hβ
      simp only [partialExponent, Finset.sum_singleton]
      omega
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨α, ha, _, hc⟩ := hm i j (Ne.symm hj)
    have hh := degree_dimension_eq_of_support_bound h {i} hu
      ⟨α, lt_of_le_of_ne (h.coefficients_nonnegative α) (Ne.symm hc),
        by simpa only [partialExponent, Finset.sum_singleton] using ha⟩
    simpa only [partialBodySum, Finset.sum_singleton] using hh
  · intro i j hij
    obtain ⟨α, ha, hb, hc⟩ := hm i j hij
    have hu (β : MultiIndex 3 3) (_ : c β ≠ 0) : partialExponent {i, j} β ≤ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)).trans_eq β.property
    have hh := degree_dimension_eq_of_support_bound h {i, j} hu
      ⟨α, lt_of_le_of_ne (h.coefficients_nonnegative α) (Ne.symm hc),
        by simp [partialExponent, Finset.sum_pair hij, ha, hb]⟩
    rw [partialBodySum, Finset.sum_pair hij, affineDimension, ConvexBody.coe_add,
      TauCeti.vectorSpan_add (K i).nonempty (K j).nonempty] at hh
    exact Submodule.eq_top_of_finrank_eq (by simpa [Space] using hh)

end Papers.HeineShephard.VolumePolynomials

end
