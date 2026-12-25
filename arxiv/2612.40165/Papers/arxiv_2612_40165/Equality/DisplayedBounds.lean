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

public import Papers.arxiv_2612_40165.Equality.FaceEquality
public import Papers.arxiv_2612_40165.ConeSeven.LowerEuler

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Integral normalizations and dimension three

The earlier formalization divided both sides of the facet estimate
by two. We use the undivided version of (5.2) on the manuscript page.
In dimension three Euler gives equalities without a stacking hypothesis.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- The two automatic equalities in dimension three. -/
theorem IsCubical.equalities_three (hc : IsCubical P) (hd : P.dim = 3) :
    2 * P.vertices.card = faceNumber P 1 + 4 ∧ P.vertices.card = faceNumber P 2 + 2 := by
  have he := LowerEuler.alternating_face_numbers P
  have ht := LowerEuler.top_face_number P
  rw [hd] at he ht
  norm_num [Finset.sum_range_succ, ht, faceNumber_zero] at he
  have hi := hc.edge_facet_incidence_three P hd
  have he' : P.vertices.card = faceNumber P 2 + 2 := by
    have hi' : (faceNumber P 1 : ℝ) = 2 * faceNumber P 2 := by exact_mod_cast hi
    exact_mod_cast (show (P.vertices.card : ℝ) = faceNumber P 2 + 2 by linarith)
  omega

theorem IsCubical.edge_equality_three (hc : IsCubical P) (hd : P.dim = 3) :
    (P.dim + 1) * P.vertices.card = 2 * faceNumber P 1 + 2 ^ P.dim := by
  have he := (hc.equalities_three hd).1
  norm_num [hd]
  omega

theorem IsCubical.edge_real_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    ((P.dim : ℝ) + 1) / 2 * P.vertices.card - 2 ^ (P.dim - 1) = faceNumber P 1 ↔
      IsStackedCubical P := by
  have hp : (2 : ℝ) ^ P.dim = 2 * 2 ^ (P.dim - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have he : ((P.dim : ℝ) + 1) * P.vertices.card = 2 * faceNumber P 1 + 2 ^ P.dim ↔
      IsStackedCubical P := by exact_mod_cast hc.edge_equality_iff_stacked hd
  rw [← he, hp]
  constructor <;> intro h <;> linarith

theorem facet_scaling (d F : ℕ) (hd : 3 ≤ d) :
    2 ^ (d - 1) * F + (d - 2) * 2 ^ d =
      2 * (2 ^ (d - 2) * F + (d - 2) * 2 ^ (d - 1)) := by
  have hp : (2 : ℕ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hq : (2 : ℕ) ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    rw [mul_comm, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
  rw [hp, hq]
  ring

theorem IsCubical.facet_bound_displayed (hc : IsCubical P) (hd : 3 ≤ P.dim) :
    2 * (P.dim - 1) * P.vertices.card ≤
      2 ^ (P.dim - 1) * faceNumber P (P.dim - 1) + (P.dim - 2) * 2 ^ P.dim := by
  rw [facet_scaling _ _ hd, mul_assoc]
  exact Nat.mul_le_mul_left 2 (hc.facet_lower_bound_nat P hd)

theorem IsCubical.facet_displayed_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    2 * (P.dim - 1) * P.vertices.card =
      2 ^ (P.dim - 1) * faceNumber P (P.dim - 1) + (P.dim - 2) * 2 ^ P.dim ↔
      IsStackedCubical P := by
  rw [facet_scaling _ _ (by omega), mul_assoc, ← hc.facet_equality_iff_stacked hd]
  omega

end PolytopeGeometry

end Papers.arxiv_2612_40165
