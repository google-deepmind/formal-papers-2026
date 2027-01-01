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

public import Papers.arxiv_2612_40165.ConeSeven.Polar

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Finite convex configurations with labelled exposed points

Coordinates can be given as ordinary tuples. A strict supporting
functional for each tuple ensures that all and only the specified
labels become extreme vertices of the geometric convex hull.
-/

open Set

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {L : Type*}

/-- Labels maximizing an ordinary dot product. -/
def winners (p : L → Fin n → ℝ) (u : Fin n → ℝ) : Set L :=
  {v | ∀ w, p w ⬝ᵥ u ≤ p v ⬝ᵥ u}

theorem mem_winners_iff {p : L → Fin n → ℝ} {u : Fin n → ℝ} {r : ℝ}
    (h : ∀ w, p w ⬝ᵥ u ≤ r) (he : ∃ w, p w ⬝ᵥ u = r) (v : L) :
    v ∈ winners p u ↔ p v ⬝ᵥ u = r := by
  obtain ⟨w, hw⟩ := he
  exact ⟨fun hv => le_antisymm (h v) (hw ▸ hv w), fun hv t => (h t).trans_eq hv.symm⟩

/-- Distinct labels are individually exposed, without presupposing a
combinatorial type, a dimension or a face count. -/
structure Configuration (L : Type*) (n : ℕ) where
  /-- Coordinates of each labelled point in real affine space. -/
  point : L → Fin n → ℝ
  /-- A linear functional exposes each label by itself. -/
  singleton : ∀ v, ∃ u, winners point u = {v}

namespace Configuration

variable (C : Configuration L n)

/-- The functional represented by a real coordinate tuple. -/
def functional (u : Fin n → ℝ) : E n →L[ℝ] ℝ :=
  ∑ i, u i • EuclideanSpace.proj i

@[simp] theorem functional_apply (u : Fin n → ℝ) (x : E n) :
    functional u x = x.ofLp ⬝ᵥ u := by
  rw [dotProduct_comm]
  simp [functional, dotProduct]

theorem exists_functional (l : E n →L[ℝ] ℝ) : ∃ u, functional u = l := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  obtain ⟨u, h⟩ := Polar.Chart.exists_dot (l.toLinearMap.comp e.symm.toLinearMap)
  refine ⟨u, ?_⟩
  ext x
  rw [functional_apply, h]
  rfl

theorem point_injective : Function.Injective C.point := by
  intro v w h
  obtain ⟨u, hu⟩ := C.singleton w
  have hw : w ∈ winners C.point u := hu.symm.subset (Set.mem_singleton _)
  have hv : v ∈ winners C.point u := fun z => by rw [h]; exact hw z
  exact Set.mem_singleton_iff.mp (hu.subset hv)

/-- Geometric coordinates, with the Euclidean norm. -/
def pos (v : L) : E n := WithLp.toLp 2 (C.point v)

theorem pos_injective : Function.Injective C.pos := fun _ _ h =>
  C.point_injective (congrArg (fun x : E n => x.ofLp) h)

variable [Fintype L]

open Classical in
/-- The vertex list of the hull. -/
def points : Finset (E n) := Finset.univ.image C.pos

@[simp] theorem mem_points (x : E n) : x ∈ C.points ↔ ∃ v, C.pos v = x := by
  simp [points]

theorem mem_hull (v : L) : C.pos v ∈ convexHull ℝ (C.points : Set (E n)) :=
  subset_convexHull ℝ _ ((C.mem_points _).mpr ⟨v, rfl⟩)

theorem mem_exposed_iff (u : Fin n → ℝ) (v : L) :
    C.pos v ∈ (functional u).toExposed (convexHull ℝ (C.points : Set (E n))) ↔
      v ∈ winners C.point u := by
  constructor
  · intro h w
    have := h.2 _ (C.mem_hull w)
    rw [functional_apply, functional_apply] at this
    exact this
  · intro h
    refine ⟨C.mem_hull _, ?_⟩
    have hs : (C.points : Set (E n)) ⊆ {z | functional u z ≤ functional u (C.pos v)} := by
      intro z hz
      obtain ⟨w, rfl⟩ := (C.mem_points z).mp hz
      change functional u (C.pos w) ≤ functional u (C.pos v)
      rw [functional_apply, functional_apply]
      exact h w
    exact fun _ hx => convexHull_min hs
      (convex_halfSpace_le (functional u).toLinearMap.isLinear _) hx

theorem vertices_eq :
    (C.points : Set (E n)) = (convexHull ℝ (C.points : Set (E n))).extremePoints ℝ := by
  refine Set.Subset.antisymm ?_ extremePoints_convexHull_subset
  intro z hz
  obtain ⟨v, rfl⟩ := (C.mem_points z).mp hz
  obtain ⟨u, hu⟩ := C.singleton v
  let H := convexHull ℝ (C.points : Set (E n))
  have hv : C.pos v ∈ (functional u).toExposed H :=
    (C.mem_exposed_iff u v).mpr (hu.symm.subset (Set.mem_singleton _))
  have he : (functional u).toExposed H = {C.pos v} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hv)
    intro x hx
    have hy := PlatoniciL3.faccia_argmax C.points (functional u) hx.1 hx.2
    refine convexHull_min ?_ (convex_singleton _) hy
    rintro y ⟨hy, h⟩
    obtain ⟨w, rfl⟩ := (C.mem_points y).mp hy
    have hw : C.pos w ∈ (functional u).toExposed H :=
      ⟨C.mem_hull _, fun p hp => (hx.2 p hp).trans_eq h.symm⟩
    have h' := Set.mem_singleton_iff.mp (hu.subset ((C.mem_exposed_iff _ _).mp hw))
    exact congrArg C.pos h'
  have hex : IsExposed ℝ H {C.pos v} := he ▸ ContinuousLinearMap.toExposed.isExposed
  exact hex.isExtreme.mem_extremePoints

variable [Nonempty L]

/-- The finite convex polytope cut out by these exposed vertices. -/
def poly : ConvexPolytope n :=
  ⟨C.points, Finset.univ_nonempty.image C.pos, C.vertices_eq⟩

/-- Identify the labels with the genuine geometric extreme points. -/
def equiv : L ≃ VertexType C.poly := by
  let f (v : L) : VertexType C.poly := ⟨C.pos v, (C.mem_points _).mpr ⟨v, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => C.pos_injective (congrArg Subtype.val h), ?_⟩
  intro x
  obtain ⟨v, hv⟩ := (C.mem_points _).mp x.property
  exact ⟨v, Subtype.ext hv⟩

@[simp] theorem equiv_val (v : L) : (C.equiv v).val = C.pos v := rfl

theorem card : C.poly.vertices.card = Fintype.card L :=
  (Fintype.card_coe _).symm.trans (Fintype.card_congr C.equiv.symm)

/-- No nonzero functional is constant on the configuration. This suffices
for full dimension and is convenient for projected cubes. -/
theorem fullDim (h : ∀ u, winners C.point u = Set.univ → u = 0) : C.poly.dim = n := by
  have hs : vectorSpan ℝ (C.poly.vertices : Set (E n)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    by_contra hx
    obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem hx
    obtain ⟨u, hu⟩ := exists_functional l.toContinuousLinearMap
    have hv (v : L) : functional u (C.pos v) = l (C.pos v) := by rw [hu]; rfl
    have hall : winners C.point u = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v w
      have hzero : l (C.pos w - C.pos v) = 0 := hk
        (vsub_mem_vectorSpan ℝ (C.equiv w).property (C.equiv v).property)
      rw [map_sub, ← hv w, ← hv v, functional_apply, functional_apply] at hzero
      exact le_of_eq (sub_eq_zero.mp hzero)
    have hux : functional u x = l x := by rw [hu]; rfl
    rw [h u hall, functional_apply, dotProduct_zero] at hux
    exact hl hux.symm
  rw [dim_eq_vertices_span, hs, finrank_top]
  exact finrank_euclideanSpace_fin

end Configuration

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
