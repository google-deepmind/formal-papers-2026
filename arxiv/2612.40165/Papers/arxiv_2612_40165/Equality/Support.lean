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
public import Papers.arxiv_2612_40165.Equality.Axes

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Supporting coordinates for a cube frame

At a labelled point, the sides through it give a diagonal system of
supporting functionals. We work in an arbitrary subset of the original
polytope containing all the labels, in particular in a flat section.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n}

theorem face_functional {F : Set (E n)} (hf : P.IsFace F) {x : E n} (hx : x ∈ F) :
    ∃ f : E n →L[ℝ] ℝ, (∀ y ∈ P.toSet, f y ≤ f x) ∧
      ∀ y ∈ P.toSet, y ∈ F ↔ f y = f x := by
  obtain ⟨f, he⟩ := hf.1 hf.2
  rw [he] at hx ⊢
  refine ⟨f, hx.2, ?_⟩
  intro y hy
  exact ⟨fun h => le_antisymm (hx.2 y hy) (h.2 x hx.1),
    fun h => ⟨hy, fun z hz => (hx.2 z hz).trans_eq h.symm⟩⟩

theorem face_of_functional {F : Set (E n)} {x : E n} (hx : x ∈ F)
    (hsub : F ⊆ P.toSet) (f : E n →L[ℝ] ℝ) (hmax : ∀ y ∈ P.toSet, f y ≤ f x)
    (he : ∀ y ∈ P.toSet, y ∈ F ↔ f y = f x) : P.IsFace F := by
  refine ⟨fun _ => ⟨f, ?_⟩, ⟨x, hx⟩⟩
  ext y
  exact ⟨fun hy => ⟨hsub hy, fun z hz =>
    (hmax z hz).trans_eq ((he y (hsub hy)).mp hy).symm⟩,
    fun h => (he y h.1).mpr (le_antisymm (hmax y h.1) (h.2 x (hsub hx)))⟩

namespace CubeFrame

/-- Toggle membership of one index in the label. -/
def toggle (s : Label k) (i : Fin k) : Label k :=
  if i ∈ s then s.erase i else insert i s

@[simp] theorem bit_toggle (s : Label k) (i : Fin k) :
    bit (toggle s i) i = !(bit s i) := by
  by_cases h : i ∈ s <;> simp [toggle, h, bit]

theorem bit_other (s : Label k) {j i : Fin k} (h : i ≠ j) :
    bit (toggle s j) i = bit s i := by
  by_cases hj : j ∈ s <;> simp [toggle, h, hj, bit]

variable {B : CubeFrame n k} {S : Set (E n)}

theorem IsBoundary.in_polytope (h : B.IsBoundary P) (s : Label k) : B.x s ∈ P.toSet :=
  subset_convexHull ℝ _ (h.vertices s)

theorem IsBoundary.body_subset (h : B.IsBoundary P) : B.body ⊆ P.toSet :=
  convexHull_mono (Finset.coe_subset.mpr h.points_subset)

theorem IsBoundary.support (h : B.IsBoundary P) (s : Label k) (i : Fin k) :
    ∃ f : E n →L[ℝ] ℝ, (∀ y ∈ P.toSet, f y ≤ f (B.x s)) ∧
      ∀ y ∈ P.toSet, y ∈ B.side i (bit s i) ↔ f y = f (B.x s) :=
  face_functional (h.face i _) ((h.label_mem_side _ _ _).mpr rfl)

theorem IsBoundary.axes (h : B.IsBoundary P) (hS : ∀ s, B.x s ∈ S) (s : Label k) :
    ∃ A : AxisData S (B.x s) (fun i => B.x (toggle s i)),
      (∀ i y, y ∈ P.toSet → A.form i y ≤ A.form i (B.x s)) ∧
      ∀ i y, y ∈ P.toSet → (y ∈ B.side i (bit s i) ↔ A.form i y = A.form i (B.x s)) := by
  choose f hmax he using h.support s
  have hp (i : Fin k) : 0 < f i (B.x s - B.x (toggle s i)) := by
    rw [map_sub, sub_pos]
    refine lt_of_le_of_ne (hmax i _ (h.in_polytope _)) ?_
    intro hbad
    have := (he i _ (h.in_polytope _)).mpr hbad
    rw [h.label_mem_side, bit_toggle] at this
    simp at this
  have ho (i j : Fin k) (hij : i ≠ j) :
      f i (B.x s - B.x (toggle s j)) = 0 := by
    rw [map_sub, sub_eq_zero, eq_comm, ← he i _ (h.in_polytope _), h.label_mem_side,
      bit_other _ hij]
  exact ⟨⟨hS s, fun i => hS _, f, hp, ho⟩, hmax, he⟩

theorem IsBoundary.dim_lower (h : B.IsBoundary P) (hS : ∀ s, B.x s ∈ S) :
    k ≤ faceDim S := by
  obtain ⟨A, _⟩ := h.axes hS ∅
  exact A.dim_lower

end CubeFrame
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
