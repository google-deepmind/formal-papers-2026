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

public import Papers.arxiv_2612_40165.ConeSeven.StackedFigures
public import Papers.arxiv_2612_40165.ConeSeven.StackedCoordinates
public import Papers.arxiv_2612_40165.ConeSeven.FrustumCounts
public import Papers.arxiv_2612_40165.Equality.EdgeEquality

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Attained points on the first two coordinate facets

The second coordinate vanishes exactly at the sharp edge count. The
geometric equality theorem then forces stackedness. We also check the
pointwise link identity and its sum, independently of the direct
stacking calculation of the complete vector.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- The closing characterization holds in every dimension at least four. -/
theorem IsCubical.longG_two_zero_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    longG P.dim (realFaces P) 2 = 0 ↔ GeometricallyStacked P := by
  rw [← hc.edge_equality_iff_geometrically_stacked hd,
    longG_two _ (by omega), sub_eq_zero, eq_comm]
  simp only [realFaces, faceNumber_zero]
  norm_cast

theorem IsCubical.second_zero_iff_stacked (hc : IsCubical P) (hd : P.dim = 7) :
    gSeven P 1 = 0 ↔ IsStackedCubical P := by
  change longG 7 (realFaces P) 2 = 0 ↔ _
  rw [stacked_iff_geometrically_stacked (by omega)]
  simpa only [hd] using hc.longG_two_zero_iff_stacked (by omega)

/-- Every prescribed first-axis multiple is attained by a genuine
geometric stacking. The vector calculation used only the coordinates. -/
theorem frusta_geometrically_stacked (t : ℕ) :
    GeometricallyStacked (Frusta.stack t).poly := by
  have hd := Frusta.dimension t
  apply (stacked_iff_geometrically_stacked (P := (Frusta.stack t).poly) (by omega)).mp
  apply ((Frusta.cubical t).second_zero_iff_stacked hd).mp
  rw [Frusta.vector]
  simp

/-- Exactly `t` convex gluing operations starting from a combinatorial seven-cube. -/
def SevenStackings : ℕ → ConvexPolytope n → Prop
  | 0, R => CombinatoriallyEquivalent R (standardCube 7)
  | t + 1, R => ∃ Q C, SevenStackings t Q ∧ Nonempty (CubeStacking Q C R)

/-- For dimension seven, counting vertices recovers the length of the
actual geometric construction. -/
theorem GeometricallyStacked.sevenStackings (hs : GeometricallyStacked P)
    (hd : P.dim = 7) (t : ℕ) (hv : P.vertices.card = 128 + 64 * t) :
    SevenStackings t P := by
  induction hs generalizing t with
  | @cube d Q hpos hcube =>
    obtain ⟨e⟩ := hcube
    have hdim := faceOrderIso_dim e
    rw [show (standardCube d).dim = d from ipercubo_isFullDim _ hpos, hd] at hdim
    subst d
    rw [vertices_card_eq_of_faceOrderIso e, standardCube_vertices_card] at hv
    have ht : t = 0 := by norm_num at hv; omega
    subst t
    exact ⟨e⟩
  | @stack Q C R hq s ih =>
    obtain ⟨f⟩ := s.facet_stacking
    rw [f.dimension] at hd
    rw [f.vertices_increment (hq.isStackedCubical.isCubical (by omega)) (by omega), hd] at hv
    obtain ⟨m, hm⟩ := hq.isStackedCubical.vertices_seven hd
    have ht : t = m + 1 := by omega
    subst t
    exact ⟨Q, C, ih hd m hm, ⟨s⟩⟩

/-- For every natural number there is a concrete polytope obtained
by exactly that many stackings, with the displayed long differences. -/
theorem frusta_exact_steps (t : ℕ) :
    SevenStackings t (Frusta.stack t).poly ∧
      gSeven (Frusta.stack t).poly = ((64 : ℝ) * t) • axis 0 := by
  refine ⟨(frusta_geometrically_stacked t).sevenStackings (Frusta.dimension t) t ?_,
    Frusta.vector t⟩
  rw [Frusta.vertices]
  ring

/-- At every individual geometric vertex figure the second simplicial
difference vanishes. -/
theorem IsStackedCubical.figure_second_zero (hs : IsStackedCubical P) (hd : P.dim = 7)
    {v : VertexType P} (D : DatiFetta P v.val) :
    simplexH 6 (realFaces D.politopo) 2 - simplexH 6 (realFaces D.politopo) 1 = 0 := by
  have he : SharpEdge P := hs.edge_equality (by omega)
  have hc := he.squares_eq (hs.isCubical (by omega)) (by omega) v
  rw [← D.vertices_card_eq_degree, ← D.faceNumber_eq_incidentFaceNumber 1, hd] at hc
  norm_num [Nat.choose] at hc
  have hr : (6 : ℝ) * D.politopo.vertices.card = faceNumber D.politopo 1 + 21 := by
    exact_mod_cast hc
  norm_num [simplexH, Finset.sum_range_succ, Nat.choose, realFaces, faceNumber_zero]
  linarith

/-- The vertex figures on the second facet, including their combinatorial
type and the individual simplicial equalities. -/
theorem IsCubical.figures_of_second_zero (hc : IsCubical P) (hd : P.dim = 7)
    (h : gSeven P 1 = 0) {v : VertexType P} (D : DatiFetta P v.val) :
    IsStackedSimplicial D.politopo ∧
    simplexH 6 (realFaces D.politopo) 2 - simplexH 6 (realFaces D.politopo) 1 = 0 := by
  have hs := (hc.second_zero_iff_stacked hd).mp h
  exact ⟨hs.vertexFigure (by omega) D, hs.figure_second_zero hd D⟩

/-- Summing the pointwise equalities gives the simultaneous third zero. -/
theorem IsCubical.third_zero_of_second_zero (hc : IsCubical P) (hd : P.dim = 7)
    (h : gSeven P 1 = 0) : gSeven P 2 = 0 := by
  let D (v : VertexType P) : DatiFetta P v.val :=
    Classical.choice (esiste_datiFetta P v.property (by change 1 ≤ P.dim; omega))
  have he : (∑ v, (simplexH 6 (realFaces (D v).politopo) 2 -
      simplexH 6 (realFaces (D v).politopo) 1)) = gSeven P 1 + gSeven P 2 :=
    hc.link_g hd (by decide) D (i := 1) (by decide)
  rw [h, zero_add] at he
  exact he.symm.trans (Finset.sum_eq_zero fun v _ => (hc.figures_of_second_zero hd h (D v)).2)

/-- The only actual vector on the first facet is zero. -/
theorem attained_first_zero : {x ∈ cubicalGeneratorsSeven | x 0 = 0} = {(0 : Triple)} := by
  ext x
  constructor
  · rintro ⟨⟨m, Q, hc, hd, rfl⟩, h⟩
    exact hc.gSeven_eq_zero_of_first_zero hd h
  · rintro rfl
    exact ⟨by simpa using Frusta.first_axis_point 0, rfl⟩

/-- Exactly the nonnegative integer multiples of 64 occur on the first
axis. The assertion concerns actual generators before taking the cone. -/
theorem attained_second_zero :
    {x ∈ cubicalGeneratorsSeven | x 1 = 0} =
      Set.range (fun t : ℕ => ((64 : ℝ) * t) • axis 0) := by
  ext x
  constructor
  · rintro ⟨⟨m, Q, hc, hd, rfl⟩, h⟩
    obtain ⟨t, ht⟩ := ((hc.second_zero_iff_stacked hd).mp h).gSeven_multiple hd
    exact ⟨t, ht.symm⟩
  rintro ⟨t, rfl⟩
  exact ⟨Frusta.first_axis_point t, by simp⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
