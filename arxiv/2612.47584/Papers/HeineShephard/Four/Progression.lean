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

public import Papers.HeineShephard.Four.Diagonals

/-!
# Geometric progressions of edge directions

The jumps in the third list are the ratios of the first two slopes.
Their multiplicities are the sizes of the corresponding diagonals.
All the quantities needed for the two deficits reduce to finite sums of
dyadic rationals.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Finset PlanarInteraction PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

/-- The factor left in the corner kernel at logarithmic distance `k`. -/
def dyadic (k : ℤ) : ℝ := min ((2 : ℝ) ^ k) ((2 : ℝ) ^ (-k))

theorem dyadic_pos (k : ℤ) : 0 < dyadic k := by unfold dyadic; positivity

theorem dyadic_neg (k : ℤ) : dyadic (-k) = dyadic k := by simp [dyadic, min_comm]

theorem dyadic_nat (i : ℕ) : dyadic i = (1/2 : ℝ)^i := by
  rw [dyadic, min_eq_right (zpow_le_zpow_right₀ (by norm_num) (by omega))]
  simp [zpow_neg]

/-- The sloping edges of the second and third polygons in (4.7). -/
def progression (n : ℕ) (a : ℝ) (i : Fin n) : Plane :=
  (a * 2 ^ (-(i.val + 1 : ℤ)), a * 2 ^ (i.val + 1 : ℤ))

/-- The first polygon's cut after merging the parallel edges.
Its scale is `c = R a² / (R + 1)`. -/
def merged (n : ℕ) (c : ℝ) (i : Offsets n) : Plane :=
  (-((c * weight i) * 2 ^ (-offset i)), (c * weight i) * 2 ^ offset i)

/-- The unmerged edge with logarithmic slope index `k`. -/
def jump (c : ℝ) (k : ℤ) : Plane := (-(c * 2 ^ (-k)), c * 2 ^ k)

theorem progression_interaction {a : ℝ} (ha : 0 < a) {n : ℕ} (i j : Fin n) :
    interactionEdge (progression n a i) (progression n a j) =
      jump (a ^ 2) (j.val - i.val) := by
  simp only [interactionEdge, progression, ite_eq_left (by positivity :
    0 < a * 2 ^ (-(i.val + 1 : ℤ)) * (a * 2 ^ (-(j.val + 1 : ℤ)))),
    abs_of_pos (show 0 < a * 2 ^ (-(i.val + 1 : ℤ)) by positivity),
    abs_of_pos (show 0 < a * 2 ^ (-(j.val + 1 : ℤ)) by positivity), jump]
  ext
  · rw [show -(j.val - i.val : ℤ) = -(j.val + 1) + (i.val + 1) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-(j.val + 1)) (i.val + 1)]
    ring
  · rw [show (j.val - i.val : ℤ) = -(i.val + 1) + (j.val + 1) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-(i.val + 1)) (j.val + 1)]
    ring

private theorem dyadic_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : ℤ) :
    min (a * 2 ^ (-i) * (b * 2 ^ j)) (a * 2 ^ i * (b * 2 ^ (-j))) =
      a * b * dyadic (j - i) := by
  rw [dyadic, mul_min_of_nonneg _ _ (mul_pos ha hb).le, neg_sub,
    sub_eq_neg_add, sub_eq_neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1 <;> ring

theorem pair_jump {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : ℤ) :
    pairKernel (jump a i) (jump b j) = a * b * dyadic (j - i) := by
  rw [pairKernel_eq_min]
  simp only [jump, neg_mul_neg, abs_neg, ite_eq_left (And.intro (by positivity)
    (by positivity) : 0 < a * 2 ^ (-i) * (b * 2 ^ (-j)) ∧ 0 < a * 2 ^ i * (b * 2 ^ j))]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity),
    abs_of_pos (by positivity), dyadic_min ha hb]

theorem pair_progression {a : ℝ} (ha : 0 < a) {n : ℕ} (i j : Fin n) :
    pairKernel (progression n a i) (progression n a j) =
      a ^ 2 * dyadic (j.val - i.val) := by
  rw [pairKernel_eq_min, ite_eq_left, sq]
  · simp only [progression]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity),
      abs_of_pos (by positivity), dyadic_min ha ha, add_sub_add_right_eq_sub]
  · unfold progression
    constructor <;> positivity

/-- Area factor of a single cut. -/
def singleSum (n : ℕ) : ℝ := ∑ i : Fin n, ∑ j : Fin n, dyadic (j.val - i.val)

/-- Area factor of the optimal cut. -/
def mergedSum (n : ℕ) : ℝ :=
  ∑ i : Offsets n, ∑ j : Offsets n, weight i * weight j * dyadic (offset j - offset i)

theorem single_area {a : ℝ} (ha : 0 < a) (n : ℕ) :
    cornerPairing (progression n a) (progression n a) = a^2 * singleSum n := by
  simp only [cornerPairing, pair_progression ha, singleSum, mul_sum]

theorem merged_area {c : ℝ} (hc : 0 < c) (n : ℕ) :
    cornerPairing (merged n c) (merged n c) = c^2 * mergedSum n := by
  simp only [cornerPairing, mergedSum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change pairKernel (jump _ _) (jump _ _) = _
  rw [pair_jump (mul_pos hc (weight_pos i)) (mul_pos hc (weight_pos j))]
  ring

theorem merged_loss {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (n : ℕ) :
    cornerPairing (merged n c) (productEdges (progression n a) (progression n a)) =
      c * a ^ 2 * mergedSum n := by
  simp only [cornerPairing, mergedSum, mul_sum, Fintype.sum_prod_type, productEdges,
    progression_interaction ha]
  refine sum_congr rfl fun i _ => ?_
  let f (z : ℤ) := pairKernel (merged n c i) (jump (a ^ 2) z)
  rw [sum_offsets n f]
  refine sum_congr rfl fun j _ => ?_
  change weight j * pairKernel (jump _ _) (jump _ _) = _
  rw [pair_jump (mul_pos hc (weight_pos i)) (sq_pos_of_pos ha)]
  ring

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
