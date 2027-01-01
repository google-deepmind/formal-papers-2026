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

public import Papers.arxiv_2612_40165.Equality.ModelSeries
public import Papers.arxiv_2612_40165.Equality.SimplicialLinks
public import Papers.arxiv_2612_40165.ConeSeven.LowerEuler

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Boundary series of the sparse simplicial links

In a simplicial polytope, each proper face of dimension `i` has
`i+1` vertices. Double counting identifies the derivative with the sum
of the vertex-figure series. Induced sparsity descends to these figures.
In dimension two the initial value follows from Euler's relation.
-/

open Set Polynomial Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Sparsity Cubical.BoundarySeries

variable {n : ℕ} {P : ConvexPolytope n}

/-- The empty face contributes the constant one. The whole polytope is excluded. -/
def boundarySeries (P : ConvexPolytope n) : ℝ[X] :=
  1 + ∑ i ∈ range P.dim, (faceNumber P i : ℝ[X]) * X ^ (i + 1)

theorem boundarySeries_zero (P : ConvexPolytope n) : (boundarySeries P).eval 0 = 1 := by
  simp [boundarySeries, eval_finsetSum]

theorem IsSimplicial.figure_incidences (hs : IsSimplicial P)
    (D : (v : VertexType P) → DatiFetta P v.val) (i : ℕ) (hi : i + 1 < P.dim) :
    ∑ v, faceNumber (D v).politopo i = faceNumber P (i + 1) * (i + 2) := by
  apply sum_vertexFigure_faceNumber_of_uniform_vertices D
  intro F
  obtain ⟨K, hK, hdK, hFK⟩ := face_contained_in_facet P F.val.property
    (by rw [F.property]; exact hi)
  have he := simplicial_ridge_vertices_card P hs F.val.property ⟨⟨K, hK⟩, hdK⟩ hFK
  rw [faceVertices_card P F.val.property, F.property] at he
  exact he

theorem IsSimplicial.derivative_series (hs : IsSimplicial P) (hd : 1 ≤ P.dim)
    (D : (v : VertexType P) → DatiFetta P v.val) :
    derivative (boundarySeries P) = ∑ v, boundarySeries (D v).politopo := by
  have he (v : VertexType P) : (D v).politopo.dim = P.dim - 1 := by
    have := (D v).politopo_dim_add_one hd
    omega
  unfold boundarySeries
  simp only [map_add, derivative_one, zero_add, map_sum, derivative_natCast_mul,
    derivative_pow_succ, derivative_X, mul_one, he, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_coe]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hd]
  rw [sum_range_succ', add_comm, sum_comm (s := univ)]
  congr 1
  · simp [faceNumber_zero]
  · apply sum_congr rfl
    intro i hi
    have h := hs.figure_incidences D i (by have := mem_range.mp hi; omega)
    rw [← sum_mul, ← Nat.cast_sum, h, Nat.cast_mul]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

theorem boundarySeries_polygon (hd : P.dim = 2) :
    boundarySeries P = model P.dim P.vertices.card := by
  have h := LowerEuler.alternating_face_numbers P
  have ht := LowerEuler.top_face_number P
  rw [hd] at ht
  rw [hd] at h
  norm_num [Finset.sum_range_succ, ht, faceNumber_zero] at h
  have he : faceNumber P 1 = P.vertices.card := by exact_mod_cast (show
    (faceNumber P 1 : ℝ) = P.vertices.card by linarith)
  simp only [boundarySeries, hd, model, simplex, increment, Finset.sum_range_succ,
    sum_range_zero, zero_add, faceNumber_zero, he, Nat.cast_ofNat]
  ring

theorem IsSimplicial.degree_formula (hs : IsSimplicial P) (hd : 3 ≤ P.dim)
    (hsp : Sparse (polytopeGraph P) P.dim) :
    ∑ v, (polytopeGraph P).degree v + (P.dim + 1) * P.dim =
      2 * P.dim * Fintype.card (VertexType P) := by
  have hlo := hs.directed_lower hd
  have hhi := hsp univ
    (by rw [card_univ, Fintype.card_coe]; have := dim_add_one_le_vertices P; omega)
  rw [card_univ] at hhi
  rw [← directed_univ]
  exact le_antisymm hhi hlo

theorem IsSimplicial.sparse_series (hs : IsSimplicial P) (hd : 2 ≤ P.dim)
    (hsp : Sparse (polytopeGraph P) P.dim) :
    boundarySeries P = model P.dim P.vertices.card := by
  induction ht : P.dim using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases h₂ : P.dim = 2
    · rw [← ht]
      exact boundarySeries_polygon h₂
    have hd3 : 3 ≤ P.dim := by omega
    let D (v : VertexType P) : DatiFetta P v.val :=
      Classical.choice (esiste_datiFetta P v.property (by change 1 ≤ P.dim; omega))
    have hfig (v : VertexType P) :
        boundarySeries (D v).politopo = model (m - 1) ((polytopeGraph P).degree v) := by
      have hdim := (D v).politopo_dim_add_one (by omega)
      rw [← (D v).vertices_card_eq_degree]
      exact ih _ (by omega) ((D v).isSimplicial_of_simplicial hs (by omega)) (by omega)
        ((D v).sparse_figure hs hd3 hsp) (by omega)
    apply eq_of_derivative
    · rw [hs.derivative_series (by omega) D]
      simp_rw [hfig]
      have hsum := hs.degree_formula hd3 hsp
      have hmodel := sum_model (m - 1) (fun v => (polytopeGraph P).degree v)
        (by rwa [show m - 1 + 1 = P.dim by omega, show m - 1 + 2 = P.dim + 1 by omega])
      rwa [show m - 1 + 1 = m by omega, Fintype.card_coe] at hmodel
    · rw [boundarySeries_zero, model_zero m _ (by omega)]

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
