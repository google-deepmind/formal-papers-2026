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
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Manifolds.VertexLink

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Simplicial links of cubical vertices

In each cube containing a vertex, the neighbours of that vertex span
one simplex. Inclusion of nonempty simplices corresponds exactly to
inclusion of the corresponding cells.
-/

noncomputable section

attribute [local instance low] Classical.propDecidable

namespace Cubical.PL

variable {ι : Type*} [DecidableEq ι]

/-- The graph of the two-element faces of a simplicial complex. -/
def abstractEdgeGraph (P : PreAbstractSimplicialComplex ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ {i, j} ∈ P.faces
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Cubical.PL

namespace Cubical.PL.CubeComplex

open Set
variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

/-- A neighbour in the one-skeleton. -/
abbrev Neighbor (v : V) := {w : V // K.graph.Adj v w}

/-- The simplex of incident directions furnished by a cell at a vertex. -/
def neighborSimplex (F : K.Cell) (v : V) : Finset (K.Neighbor v) :=
  Finset.univ.filter (fun w => w.val ∈ F.val)

@[simp] theorem mem_neighborSimplex (F : K.Cell) (v : V) (w : K.Neighbor v) :
    w ∈ K.neighborSimplex F v ↔ w.val ∈ F.val := by
  simp [neighborSimplex]

@[simp] theorem image_neighborSimplex (F : K.Cell) (v : V) :
    (K.neighborSimplex F v).image Subtype.val = K.neighborFace F.val v := by
  ext w
  simp only [Finset.mem_image, mem_neighborSimplex, mem_neighborFace]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, u.property⟩
  · rintro ⟨hw, h⟩
    exact ⟨⟨w, h⟩, hw, rfl⟩

theorem neighborSimplex_mono {F G : K.Cell} (hFG : F ≤ G) (v : V) :
    K.neighborSimplex F v ⊆ K.neighborSimplex G v := by
  intro w hw
  exact (K.mem_neighborSimplex G v w).mpr (hFG ((K.mem_neighborSimplex F v w).mp hw))

theorem neighborSimplex_subset_iff (F G : K.Cell) (v : V) (hvF : v ∈ F.val)
    (hvG : v ∈ G.val) :
    K.neighborSimplex F v ⊆ K.neighborSimplex G v ↔ F ≤ G := by
  refine ⟨?_, fun h => K.neighborSimplex_mono h v⟩
  intro h
  apply (K.neighborFace_subset_iff F G v hvF hvG).mp
  simpa only [K.image_neighborSimplex] using
    (Finset.image_subset_image (f := (Subtype.val : K.Neighbor v → V)) h)

theorem neighborSimplex_eq_iff (F G : K.Cell) (v : V) (hvF : v ∈ F.val)
    (hvG : v ∈ G.val) :
    K.neighborSimplex F v = K.neighborSimplex G v ↔ F = G := by
  constructor
  · intro h
    exact le_antisymm ((K.neighborSimplex_subset_iff F G v hvF hvG).mp h.subset)
      ((K.neighborSimplex_subset_iff G F v hvG hvF).mp h.symm.subset)
  · rintro rfl
    rfl

theorem neighborSimplex_card (F : K.Cell) (v : V) (hvF : v ∈ F.val) :
    (K.neighborSimplex F v).card = K.dimension F.val := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, K.image_neighborSimplex,
    K.neighborFace_card F v hvF]

/-- The cell consisting of a single vertex. -/
def vertexCell (v : V) : K.Cell := ⟨{v}, K.singleton_mem v⟩

@[simp] theorem mem_vertexCell (v w : V) : w ∈ (K.vertexCell v).val ↔ w = v := by
  simp [vertexCell]

theorem vertexCell_le_iff (v : V) (F : K.Cell) : K.vertexCell v ≤ F ↔ v ∈ F.val :=
  Finset.singleton_subset_iff

theorem le_vertexCell_iff (F : K.Cell) (v : V) : F ≤ K.vertexCell v ↔ F = K.vertexCell v := by
  refine ⟨?_, fun h => h.le⟩
  intro h
  apply le_antisymm h
  apply (K.vertexCell_le_iff v F).mpr
  obtain ⟨w, hw⟩ := K.nonempty F.val F.property
  have hwv : w = v := (K.mem_vertexCell v w).mp (h hw)
  exact hwv ▸ hw

@[simp] theorem neighborSimplex_vertexCell (v : V) :
    K.neighborSimplex (K.vertexCell v) v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hwv : w.val = v := (K.mem_vertexCell v w.val).mp
    ((K.mem_neighborSimplex _ _ _).mp hw)
  exact w.property.ne hwv.symm

theorem neighborSimplex_nonempty_iff (F : K.Cell) (v : V) (hvF : v ∈ F.val) :
    (K.neighborSimplex F v).Nonempty ↔ F ≠ K.vertexCell v := by
  constructor
  · intro h heq
    simp [heq] at h
  · intro h
    apply Finset.ne_empty_iff_nonempty.mp
    intro heq
    apply h
    apply (K.neighborSimplex_eq_iff F (K.vertexCell v) v hvF (by simp)).mp
    simpa using heq

/-- The simplicial link whose vertices are incident edge directions. -/
def neighborComplex (v : V) : PreAbstractSimplicialComplex (K.Neighbor v) where
  faces := {s | s.Nonempty ∧ ∃ F : K.Cell, v ∈ F.val ∧ K.neighborSimplex F v = s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, F, hvF, hFs⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    have hsub : t.image Subtype.val ⊆ K.neighborFace F.val v := by
      rw [← K.image_neighborSimplex F v]
      exact Finset.image_subset_image (hFs ▸ hts)
    obtain ⟨G, hGF, hvG, hG⟩ := K.neighborFace_subface F v hvF _ hsub
    refine ⟨ht, G, hvG, ?_⟩
    apply Finset.image_injective Subtype.val_injective
    rw [K.image_neighborSimplex, hG]

theorem singleton_mem_neighborComplex (v : V) (w : K.Neighbor v) :
    {w} ∈ (K.neighborComplex v).faces := by
  let F : K.Cell := ⟨{v, w.val}, w.property.2.1⟩
  refine ⟨Finset.singleton_nonempty _, F, by simp [F], ?_⟩
  ext u
  simp only [mem_neighborSimplex, F, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact (u.property.ne h.symm).elim
    · exact Subtype.ext h
  · rintro rfl
    exact Or.inr rfl

/-- The graph of the simplicial link. -/
def neighborGraph (v : V) : SimpleGraph (K.Neighbor v) := abstractEdgeGraph (K.neighborComplex v)
/-- Choose the cell represented by a link simplex, defaulting to the vertex off the link. -/
def simplexCell (v : V) (s : Finset (K.Neighbor v)) : K.Cell :=
  if h : ∃ F : K.Cell, v ∈ F.val ∧ K.neighborSimplex F v = s then h.choose
  else K.vertexCell v

theorem simplexCell_neighborSimplex (F : K.Cell) (v : V) (hvF : v ∈ F.val) :
    K.simplexCell v (K.neighborSimplex F v) = F := by
  unfold simplexCell
  rw [dite_eq_left ⟨F, hvF, rfl⟩]
  have hh := Exists.choose_spec (⟨F, hvF, rfl⟩ :
    ∃ G : K.Cell, v ∈ G.val ∧ K.neighborSimplex G v = K.neighborSimplex F v)
  exact (K.neighborSimplex_eq_iff _ F v hh.1 hvF).mp hh.2

theorem simplexCell_spec (v : V) {s : Finset (K.Neighbor v)}
    (hs : s ∈ (K.neighborComplex v).faces) :
    v ∈ (K.simplexCell v s).val ∧ K.neighborSimplex (K.simplexCell v s) v = s ∧
      K.simplexCell v s ≠ K.vertexCell v := by
  obtain ⟨hne, F, hvF, rfl⟩ := hs
  rw [K.simplexCell_neighborSimplex F v hvF]
  exact ⟨hvF, rfl, (K.neighborSimplex_nonempty_iff F v hvF).mp hne⟩
theorem neighborGraph_adj_iff (v : V) (a b : K.Neighbor v) :
    (K.neighborGraph v).Adj a b ↔
      a ≠ b ∧ ∃ F : K.Cell, v ∈ F.val ∧ K.dimension F.val = 2 ∧
        K.neighborSimplex F v = {a, b} := by
  constructor
  · rintro ⟨hne, hface⟩
    obtain ⟨_, F, hvF, hF⟩ := hface
    refine ⟨hne, F, hvF, ?_, hF⟩
    rw [← K.neighborSimplex_card F v hvF, hF, Finset.card_pair hne]
  · rintro ⟨hne, F, hvF, _, hF⟩
    exact ⟨hne, by simp, F, hvF, hF⟩

end Cubical.PL.CubeComplex

end
end Papers.arxiv_2612_40165
