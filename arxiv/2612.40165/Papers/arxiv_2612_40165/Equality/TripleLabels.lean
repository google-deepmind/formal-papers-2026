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

public import Papers.arxiv_2612_40165.Equality.Boundary
public import Papers.arxiv_2612_40165.Equality.DimensionFour

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The eight vertices supplied by a good vertex in dimension four

The first component selects a colour class. In each class one vertex
is an end of the body diagonal. The three remaining vertices are
indexed by the coordinate at which they miss the opposite layer.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Four.CubeTriple

open PolytopeGeometry CubeFrame

/-- A colour and an optional index label the eight cube vertices. -/
abbrev Index := Bool × Option (Fin 3)

/-- Assign the two distinguished vertices and their neighbours to subsets of three indices. -/
def raw : Index → Label 3
  | (false, none) => ∅
  | (false, some i) => Finset.univ.erase i
  | (true, none) => Finset.univ
  | (true, some i) => {i}

theorem raw_injective : Function.Injective raw := by
  intro i j
  exact (show ∀ x y, raw x = raw y → x = y by decide) i j

/-- The bijection from the opposite-vertex labelling to the standard cube labels. -/
def indexEquiv : Index ≃ Label 3 :=
  Equiv.ofBijective raw ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨raw_injective, by simp [Index, Label, Fintype.card_finset]⟩)

theorem side_indices (i : Fin 3) (b : Bool) :
    ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      ∀ a : Index, bit (raw a) i = b ↔
        a = (b, none) ∨ a = (!b, some j) ∨ a = (!b, some l) ∨ a = (b, some i) := by
  revert i b
  decide

variable {V : Type*} {G : SimpleGraph V} {w q : V} (T : CubeTriple G w q)

/-- Read the vertex determined by a distinguished point or one of its three neighbours. -/
def point : Index → V
  | (false, none) => w
  | (false, some i) => T.high i
  | (true, none) => q
  | (true, some i) => T.low i

theorem point_color (c : G.Coloring Bool) (hw : c w = true) (b : Bool) (j : Option (Fin 3)) :
    c (T.point (b, j)) = !b := by
  have hl (i) : c (T.low i) = false := by
    rw [Bipartite.color_eq_not_of_adj c (T.low_adj i), hw]
    rfl
  have hq : c q = false := by
    rw [Bipartite.color_eq_not_of_adj c (T.high_adj 0).symm,
      Bipartite.color_eq_not_of_adj c (T.cross 0 1 (by decide)).symm, hl]
    rfl
  have hh (i) : c (T.high i) = true := by
    rw [Bipartite.color_eq_not_of_adj c (T.high_adj i), hq]
    rfl
  cases b <;> cases j <;> simp [point, hw, hq, hh, hl]

theorem point_injective (c : G.Coloring Bool) (hw : c w = true) : Function.Injective T.point := by
  rintro ⟨b, i⟩ ⟨d, j⟩ he
  have hc := congrArg c he
  rw [T.point_color c hw, T.point_color c hw] at hc
  have hbd : b = d := by simpa using congrArg Bool.not hc
  subst d
  have hn (b : Bool) (r : Fin 3) : T.point (b, none) ≠ T.point (b, some r) := by
    intro h
    apply T.opposite
    cases b
    · change w = T.high r at h
      rw [h]
      exact (T.high_adj r).symm
    · change q = T.low r at h
      rw [h]
      exact T.low_adj r
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (hn b j he).elim
  | some i =>
    cases j with
    | none => exact (hn b i he.symm).elim
    | some j =>
      have hij : i = j := by
        cases b
        · exact T.high_inj he
        · exact T.low_inj he
      rw [hij]

theorem point_edge (b : Bool) (j : Fin 3) :
    G.Adj (T.point (b, none)) (T.point (!b, some j)) := by
  cases b
  · exact T.low_adj j
  · exact T.high_adj j

theorem point_cross (b : Bool) {i j : Fin 3} (hne : i ≠ j) :
    G.Adj (T.point (b, some i)) (T.point (!b, some j)) := by
  cases b
  · exact T.cross i j hne
  · exact (T.cross j i hne.symm).symm

theorem opposite_unique (c : G.Coloring Bool) (hw : c w = true)
    (a : Index) (ha : c (T.point a) = false) (hn : ¬ G.Adj w (T.point a)) :
    T.point a = q := by
  rcases a with ⟨b, i⟩
  rw [T.point_color c hw] at ha
  cases b
  · contradiction
  · cases i with
    | none => rfl
    | some i => exact (hn (T.low_adj i)).elim

end Cubical.Four.CubeTriple

namespace PolytopeGeometry

open ConvexPolytope Cubical.Four CubeTriple CubeFrame

variable {n : ℕ} {P : ConvexPolytope n} {v q : VertexType P}

theorem SharpEdge.triple_boundary (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (T : CubeTriple (polytopeGraph P) v q)
    (c : (polytopeGraph P).Coloring Bool) (hv : c v = true) :
    (ofLabels (T.point ∘ indexEquiv.symm)
      ((T.point_injective c hv).comp indexEquiv.symm.injective)).IsBoundary P := by
  apply boundary_of_vertex_sets
  intro i b
  obtain ⟨j, l, hij, hil, hjl, hside⟩ := side_indices i b
  obtain ⟨F, hf⟩ := h.four_cycle hc (by omega)
    ((T.point_injective c hv).ne (by simp : (b, none) ≠ (b, some i)))
    ((T.point_injective c hv).ne (by simp [hjl] : (!b, some j) ≠ (!b, some l)))
    (T.point_edge b j) (T.point_cross b hij) (T.point_edge b l) (T.point_cross b hil)
  refine ⟨F.val.val, F.val.property, F.property.1, ?_⟩
  intro a
  rw [← mem_faceVertices, hf, indexEquiv.surjective.exists]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Finset.mem_insert, Finset.mem_singleton]
  change _ ↔ ∃ z, bit (raw z) i = b ∧ T.point z = a
  simp_rw [hside]
  simp only [or_and_right, exists_or, exists_eq_left, eq_comm (a := a)]

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
