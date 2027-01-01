/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Origins

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Normalizing the Lagrange rays

The interpolation denominator cancels against the value at zero. The
remaining denominator is the product of the sixteen other squared contacts.
Both parts can therefore be bounded without estimating any pairwise gaps.
-/

namespace Paper46Rays

open Polynomial Finset Paper46Simplex Paper46Weights Paper46Bounds Paper46Rows
open Paper46Bridge Paper46Scalar

noncomputable section

private theorem omit_product {M : Type*} [CommMonoid M] (i : Fin 17) (f : Fin 17 → M) :
    ∏ j ∈ univ.erase i, f j = ∏ j : Fin 16, f (i.succAbove j) := by
  have he : univ.image i.succAbove = univ.erase i := by
    rw [Fin.image_succAbove_univ]
    ext j
    simp
  rw [← he, prod_image Fin.succAbove_right_injective.injOn]

private theorem at_zero (f : Fin 16 → ℝ) :
    (∏ j, (X - C (f j))).eval 0 = ∏ j, f j := by
  simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub]
  rw [prod_neg]
  norm_num

/-- After normalization at zero, no difference of nearby contacts remains. -/
theorem ray_normalization {x : Fin 17 → ℝ} (hm : StrictMono x) (hp : ∀ i, 0 < x i)
    (i : Fin 17) (k : Fin 6) :
    (∏ j : Fin 16, nodes x (i.succAbove j)) * coord (ray x i) k =
      coord (∏ j : Fin 16, (X - C (nodes x (i.succAbove j)))) k := by
  let f (j : Fin 16) := nodes x (i.succAbove j)
  let a := ∏ j : Fin 16, (nodes x i - f j)⁻¹
  let P : ℝ[X] := ∏ j, (X - C (f j))
  have hb : Lagrange.basis univ (nodes x) i = C a * P := by
    rw [Lagrange.basis, omit_product]
    simp only [Lagrange.basisDivisor, prod_mul_distrib, a, P, f, map_prod]
  have hw : weight x i = a * ∏ j, f j := by
    rw [weight, hb, eval_mul, eval_C]
    exact congrArg (a * ·) (at_zero f)
  have he : C (∏ j, f j) * ray x i = P := by
    rw [ray, hb, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
        mul_right_comm (∏ j, f j) (weight x i)⁻¹ a,
        mul_comm (∏ j, f j) a, ← hw, mul_inv_cancel₀ (weight_ne_zero hm hp i),
        map_one, one_mul]
  change (∏ j, f j) * coord (ray x i) k = coord P k
  rw [← he, coord, coord, coeff_C_mul, mul_left_comm]

/-- Both squared endpoints use the same denominator D². -/
theorem node_bounds {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) (i : Fin 17) :
    (lower i : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * nodes (contact z) i ∧
      (D : ℝ) ^ 2 * nodes (contact z) i ≤ (upper i : ℝ) ^ 2 := by
  obtain ⟨hl, hu⟩ := contact_bounds hz i
  have hp : (0 : ℝ) ≤ lower i := by exact_mod_cast (lower_pos i).le
  rw [nodes, ← mul_pow]
  exact ⟨pow_le_pow_left₀ hp hl 2, pow_le_pow_left₀ (hp.trans hl) hu 2⟩

/-- Transfer a pair of integer cross-products using the exact normalization. -/
theorem transfer {v r p l u a b s t α β S : ℝ}
    (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) (hS : 0 < S)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hα : α ≤ t * r) (hβ : t * r ≤ β)
    (ha : a ≤ s * p) (hb : s * p ≤ b) (he : p * v = r)
    (hL : l * b * t ≤ S * s * α) (hU : S * s * β ≤ u * a * t) :
    l ≤ S * v ∧ S * v ≤ u := by
  have hs' := mul_pos hS hs
  have hc := mul_pos (mul_pos hs hp) ht
  have hmid : S * s * (t * r) = S * v * (s * p * t) := by rw [← he]; ac_rfl
  constructor
  · apply le_of_mul_le_mul_right _ hc
    rw [← hmid, ← mul_assoc l]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hl) ht.le).trans
      (hL.trans (mul_le_mul_of_nonneg_left hα hs'.le))
  · apply le_of_mul_le_mul_right _ hc
    rw [← hmid, ← mul_assoc u]
    exact (mul_le_mul_of_nonneg_left hβ hs'.le).trans (hU.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hu) ht.le))

end
end Paper46Rays

end

end Papers.other_five_squarings
