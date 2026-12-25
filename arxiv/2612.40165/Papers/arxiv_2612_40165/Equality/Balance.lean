/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.WhiteSeries

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Saturation forces equal colour classes

Both parities follow from a single identity for the h-polynomial.
The coefficient of the class difference is strictly positive in every
dimension at least four. In odd dimensions it is twice `2^(d-2) - d`.
-/

open Set Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Counting

theorem power_gt_twice (d : ℕ) (hd : 5 ≤ d) : 2 * d < 2 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show d + 1 - 1 = d - 1 + 1 by omega, pow_succ]
    omega

theorem parity_coefficient_pos (d : ℕ) (hd : 4 ≤ d) :
    0 < (2 : ℝ) ^ (d - 1) - (1 - (-1 : ℝ) ^ d) * d := by
  rcases hd.eq_or_lt with he | ht
  · norm_num [← he]
  have hp : 2 * (d : ℝ) < 2 ^ (d - 1) := by exact_mod_cast power_gt_twice d ht
  have ha : -1 ≤ (-1 : ℝ) ^ d := neg_le_of_abs_le (by rw [abs_pow, abs_neg, abs_one, one_pow])
  nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (show 0 ≤ 1 + (-1 : ℝ) ^ d by linarith)]

theorem balanced_of_evaluations {d b w e : ℕ} (hd : 4 ≤ d)
    (hs : d * b + w = e + 2 ^ (d - 1))
    (he : (2 : ℝ) ^ (d - 1) * (2 * w + 1 - (-1 : ℝ) ^ d - (b + (w : ℝ))) =
      (1 - (-1 : ℝ) ^ d) * (((d : ℝ) + 1) * w - e)) : b = w := by
  have hs' : (d : ℝ) * b + w = e + (2 : ℝ) ^ (d - 1) := by exact_mod_cast hs
  have hz : ((2 : ℝ) ^ (d - 1) - (1 - (-1 : ℝ) ^ d) * d) * (w - (b : ℝ)) = 0 := by
    linear_combination he + (1 - (-1 : ℝ) ^ d) * hs'
  have hw := (mul_eq_zero.mp hz).resolve_left (parity_coefficient_pos d hd).ne'
  exact_mod_cast (sub_eq_zero.mp hw).symm

end Cubical.Counting

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

variable {n : ℕ} {P : ConvexPolytope n} {c : (polytopeGraph P).Coloring Bool}

theorem SharpColour.balanced (hs : SharpColour P c) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) : Fintype.card (Black c) = Fintype.card (White c) := by
  let D (w : White c) : DatiFetta P w.val.val :=
    Classical.choice (esiste_datiFetta P w.val.property (by change 1 ≤ P.dim; omega))
  have he := (hc.white_series_euler D (by omega)).symm.trans (hs.white_series_links hc D hd)
  have heq : Fintype.card (Black c) + Fintype.card (White c) = P.vertices.card := by
    simpa only [VertexType, Fintype.card_coe] using card_vertices c
  rw [← heq, Nat.cast_add] at he
  exact Cubical.Counting.balanced_of_evaluations hd hs he

/-- In even dimension the proper faces of every vertex figure have Euler sum two.
Summing at white vertices gives an expression that does not depend on the colouring. -/
theorem IsCubical.white_even_euler (hc : IsCubical P) (hd : 2 ≤ P.dim) (hev : Even P.dim)
    (c : (polytopeGraph P).Coloring Bool) :
    ∑ i ∈ range (P.dim - 1), (-1 : ℝ) ^ i * ((faceNumber P (i + 1) * 2 ^ i : ℕ) : ℝ) =
      2 * Fintype.card (White c) := by
  let D (w : White c) : DatiFetta P w.val.val :=
    Classical.choice (esiste_datiFetta P w.val.property (by change 1 ≤ P.dim; omega))
  have hp : (-1 : ℝ) ^ P.dim = 1 := by
    obtain ⟨k, hk⟩ := hev
    rw [hk, ← two_mul, pow_mul]
    norm_num
  have hw (w : White c) :
      ∑ i ∈ range (P.dim - 1), (-1 : ℝ) ^ i * faceNumber (D w).politopo i = 2 := by
    have hdim := (D w).politopo_dim_add_one (by omega)
    have ht := hp
    rw [← hdim, pow_succ] at ht
    have he := LowerEuler.alternating_face_numbers (D w).politopo
    rw [sum_range_succ, LowerEuler.top_face_number, Nat.cast_one, mul_one] at he
    rw [← hdim, Nat.add_sub_cancel]
    linarith
  calc
    _ = ∑ i ∈ range (P.dim - 1), ∑ w : White c,
        (-1 : ℝ) ^ i * faceNumber (D w).politopo i := by
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, ← Nat.cast_sum, hc.white_figure_count D i (by have := mem_range.mp hi; omega)]
    _ = _ := by
      rw [sum_comm]
      simp only [hw, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- The even-dimensional balance of Blind and Blind, recalled after Corollary 3.3.
This holds for every proper two-colouring, independently of edge equality. -/
theorem IsCubical.balanced_of_even (hc : IsCubical P) (hd : 2 ≤ P.dim) (hev : Even P.dim)
    (c : (polytopeGraph P).Coloring Bool) :
    Fintype.card (Black c) = Fintype.card (White c) := by
  have h := (hc.white_even_euler hd hev (swapColoring c)).symm.trans
    (hc.white_even_euler hd hev c)
  rw [Fintype.card_congr (swappedWhiteEquiv c)] at h
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
