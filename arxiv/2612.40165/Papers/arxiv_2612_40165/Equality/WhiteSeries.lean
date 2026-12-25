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

public import Papers.arxiv_2612_40165.Equality.SimplicialSeries
public import Papers.arxiv_2612_40165.Equality.WhiteIncidence

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Two evaluations of the sum over white vertex figures

Evaluation at `-1/2` and multiplication by `2^(d-1)` is the value of
the simplicial h-polynomial at `-1`. Here we double this quantity to
keep the Euler and parity terms visible in both parities of `d`.
-/

open Set Polynomial Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite Cubical.BoundarySeries

variable {n : ℕ} {P : ConvexPolytope n} {c : (polytopeGraph P).Coloring Bool}

theorem alternating_proper_faces (P : ConvexPolytope n) (hd : 1 ≤ P.dim) :
    ∑ i ∈ range (P.dim - 1), (-1 : ℝ) ^ (i + 1) * faceNumber P (i + 1) =
      1 - (-1 : ℝ) ^ P.dim - P.vertices.card := by
  have he := LowerEuler.alternating_face_numbers P
  rw [sum_range_succ, LowerEuler.top_face_number, Nat.cast_one, mul_one] at he
  conv_lhs at he => arg 1; arg 1; rw [← Nat.sub_add_cancel hd]
  rw [sum_range_succ', pow_zero, one_mul, faceNumber_zero] at he
  linarith

theorem IsCubical.white_series (hc : IsCubical P)
    (D : (w : White c) → DatiFetta P w.val.val) (hd : 2 ≤ P.dim) :
    ∑ w, (boundarySeries (D w).politopo).eval (-1 / 2) =
      Fintype.card (White c) + (1 - (-1 : ℝ) ^ P.dim - P.vertices.card) / 2 := by
  have hdim (w : White c) : (D w).politopo.dim = P.dim - 1 := by
    have := (D w).politopo_dim_add_one (by omega)
    omega
  simp only [boundarySeries, hdim, eval_add, eval_one, eval_finsetSum, eval_natCast,
    eval_mul, eval_pow, eval_X, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [sum_comm (s := univ), ← alternating_proper_faces P (by omega), Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul, ← Nat.cast_sum, hc.white_figure_count D i (by have := mem_range.mp hi; omega),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← mul_assoc, mul_assoc
      (faceNumber P (i + 1) : ℝ), ← mul_pow]
  norm_num
  ring

theorem IsCubical.white_series_euler (hc : IsCubical P)
    (D : (w : White c) → DatiFetta P w.val.val) (hd : 2 ≤ P.dim) :
    (2 : ℝ) ^ P.dim * ∑ w, (boundarySeries (D w).politopo).eval (-1 / 2) =
      (2 : ℝ) ^ (P.dim - 1) *
        (2 * Fintype.card (White c) + 1 - (-1 : ℝ) ^ P.dim - P.vertices.card) := by
  have he : (2 : ℝ) ^ P.dim = 2 ^ (P.dim - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hc.white_series D hd, he]
  ring

theorem SharpColour.white_series_links (hs : SharpColour P c) (hc : IsCubical P)
    (D : (w : White c) → DatiFetta P w.val.val) (hd : 4 ≤ P.dim) :
    (2 : ℝ) ^ P.dim * ∑ w, (boundarySeries (D w).politopo).eval (-1 / 2) =
      (1 - (-1 : ℝ) ^ P.dim) *
        (((P.dim : ℝ) + 1) * Fintype.card (White c) - faceNumber P 1) := by
  have hw (w : White c) :
      (2 : ℝ) ^ P.dim * (boundarySeries (D w).politopo).eval (-1 / 2) =
        (1 - (-1 : ℝ) ^ P.dim) * ((P.dim : ℝ) + 1 - (D w).politopo.vertices.card) := by
    have hd' := (D w).politopo_dim_add_one (by omega)
    have hdim : ((D w).politopo.dim : ℝ) + 1 = P.dim := by exact_mod_cast hd'
    have h := eval_half (D w).politopo.dim (D w).politopo.vertices.card
    rw [hd'] at h
    rw [((D w).isSimplicial_of_cubical hc (by omega)).sparse_series (by omega)
      (hs.sparse hc hd w (D w)), h, ← hdim]
    ring
  rw [mul_sum]
  simp_rw [hw]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum,
    hc.white_degree_count D (by omega), mul_comm (Fintype.card (White c) : ℝ)]

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
