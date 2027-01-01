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

public import Papers.arxiv_2612_40165.ConeSeven.LinkSums
public import Papers.arxiv_2612_40165.ConeSeven.VertexMinimum
public import Papers.arxiv_2612_40165.EdgeBound.HigherDimensions

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The cone of geometric cubical seven-polytopes

Ambient dimension is quantified separately from intrinsic dimension. The
generators are the unscaled triples themselves. Neither the individual
inequalities nor their converse enter the definition of the cone.
-/

open Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- The three long cubical differences in dimension seven. -/
def gSeven (P : ConvexPolytope n) : Triple := triple (realFaces P)

/-- The set of triples actually attained by geometric cubical seven-polytopes. -/
def cubicalGeneratorsSeven : Set Triple :=
  {x | ∃ (m : ℕ) (Q : ConvexPolytope m), IsCubical Q ∧ Q.dim = 7 ∧ gSeven Q = x}

/-- The closed convex cone of Corollary 5.4. -/
def cubicalConeSeven := closedHull cubicalGeneratorsSeven

theorem IsCubical.generator (hc : IsCubical P) (hd : P.dim = 7) :
    gSeven P ∈ cubicalGeneratorsSeven := ⟨n, P, hc, hd, rfl⟩

@[simp] theorem gSeven_first (P : ConvexPolytope n) :
    gSeven P 0 = P.vertices.card - (128 : ℝ) := by
  simp [gSeven, realFaces, faceNumber_zero]

@[simp] theorem gSeven_second (P : ConvexPolytope n) :
    gSeven P 1 = 2 * faceNumber P 1 - 8 * (P.vertices.card : ℝ) + 128 := by
  simp [gSeven, realFaces, faceNumber_zero]

@[simp] theorem gSeven_third (P : ConvexPolytope n) :
    gSeven P 2 = 4 * (faceNumber P 2 : ℝ) - 14 * faceNumber P 1 +
      29 * P.vertices.card - 128 := by
  simp [gSeven, realFaces, faceNumber_zero]

/-- First coordinate via the sharp vertex bound. -/
theorem IsCubical.first_nonneg (hc : IsCubical P) (hd : P.dim = 7) :
    0 ≤ gSeven P 0 := by
  have hv := hc.vertex_minimum (by omega)
  rw [hd] at hv
  rw [gSeven_first, sub_nonneg]
  exact_mod_cast (show 128 ≤ P.vertices.card from hv)

/-- Second coordinate via the edge bound of Theorem 1.1. -/
theorem IsCubical.second_nonneg (hc : IsCubical P) (hd : P.dim = 7) :
    0 ≤ gSeven P 1 := by
  have he := hc.edge_bound_high_dimension P (by omega)
  rw [gSeven_second]
  norm_num [hd] at he
  linarith

theorem second_eq_zero_iff (P : ConvexPolytope n) (hd : P.dim = 7) :
    gSeven P 1 = 0 ↔
      ((P.dim : ℝ) + 1) / 2 * P.vertices.card - 2 ^ (P.dim - 1) = faceNumber P 1 := by
  rw [gSeven_second, hd]
  norm_num
  constructor <;> intro h <;> linarith

/-- At equality in the first coordinate, the polytope is a cube. -/
theorem IsCubical.cube_of_first_zero (hc : IsCubical P) (hd : P.dim = 7)
    (h : gSeven P 0 = 0) : CombinatoriallyEquivalent P (standardCube 7) := by
  rw [gSeven_first, sub_eq_zero] at h
  have hv : P.vertices.card = 2 ^ P.dim := by
    rw [hd]
    exact_mod_cast (show (P.vertices.card : ℝ) = 2 ^ 7 by norm_num; exact h)
  have hc' (k : ℕ) (hk : k = P.dim) : CombinatoriallyEquivalent P (standardCube k) := by
    subst k
    exact hc.cube_of_vertex_minimum (by omega) hv
  exact hc' 7 hd.symm

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
