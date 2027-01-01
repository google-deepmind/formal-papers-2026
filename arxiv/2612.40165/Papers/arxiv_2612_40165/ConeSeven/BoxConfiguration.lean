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

public import Papers.arxiv_2612_40165.ConeSeven.Configuration
public import Papers.arxiv_2612_40165.ConeSeven.BoxCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# From maximizing sign patterns to geometric face numbers

The optimization problem uses only finite labels and real tuples. The
resulting inequalities and equalities count faces of the actual convex hull.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry.Configuration

open ConvexPolytope BoxFaces

variable {n : ℕ} {I L : Type*} [Fintype L] [Nonempty L]
    (C : Configuration L n) (code : L ↪ Bits I)

/-- Transport sign labels to genuine extreme points. -/
def lab : VertexType C.poly ↪ Bits I := C.equiv.symm.toEmbedding.trans code

@[simp] theorem lab_equiv (v : L) : C.lab code (C.equiv v) = code v := by
  simp [lab]

theorem labels_exposed (u : Fin n → ℝ) :
    labels (C.lab code) ((functional u).toExposed C.poly.toSet) =
      code '' winners C.point u := by
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := C.equiv.surjective x
    exact ⟨v, (C.mem_exposed_iff u v).mp hx, (C.lab_equiv code v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨C.equiv v, (C.mem_exposed_iff u v).mpr hv, C.lab_equiv code v⟩

theorem winners_of_face (F : FaceType C.poly) (hF : faceDim F.val < C.poly.dim) :
    ∃ u, winners C.point u ≠ Set.univ ∧ labels (C.lab code) F.val = code '' winners C.point u := by
  obtain ⟨l, hl⟩ := F.property.1 F.property.2
  obtain ⟨u, rfl⟩ := exists_functional l
  have he : F.val = (functional u).toExposed C.poly.toSet := hl
  refine ⟨u, ?_, he ▸ C.labels_exposed code u⟩
  intro hall
  have htop : F.val = C.poly.toSet := by
    apply (face_eq_iff_vertices_eq _ F.property (toSet_isFace _)).mpr
    intro x hx
    obtain ⟨v, rfl⟩ := (C.mem_points _).mp hx
    rw [he]
    exact iff_of_true ((C.mem_exposed_iff _ _).mpr (hall.symm.subset (Set.mem_univ v)))
      (C.mem_hull _)
  exact hF.ne (congrArg faceDim htop)

/-- Exactly the proper maximizing sets contribute a box. A constant
functional would select the whole polytope. -/
theorem realized_iff {s : Bits I} {A : Finset I} :
    Realized (C.lab code) s A ↔
      ∃ u, winners C.point u ≠ Set.univ ∧ code '' winners C.point u = box s A := by
  constructor
  · rintro ⟨F, hF, he⟩
    obtain ⟨u, hu, h⟩ := C.winners_of_face code F hF
    exact ⟨u, hu, h.symm.trans he⟩
  · rintro ⟨u, hu, he⟩
    obtain ⟨v, hv, _⟩ := he.symm.subset (mem_box _ _)
    let F : FaceType C.poly := ⟨(functional u).toExposed C.poly.toSet,
      ContinuousLinearMap.toExposed.isExposed, C.pos v, (C.mem_exposed_iff u v).mpr hv⟩
    refine ⟨F, ?_, (C.labels_exposed code u).trans he⟩
    apply faceDim_lt_of_ssubset C.poly F.property (toSet_isFace C.poly)
    refine ⟨face_subset_toSet C.poly F.property, fun h => ?_⟩
    exact hu (Set.eq_univ_of_forall fun w =>
      (C.mem_exposed_iff u w).mp (h (C.mem_hull w)))

/-- It suffices to classify finite maximizers to apply the cubicality
criterion. -/
theorem boxBoundary
    (h : ∀ u, winners C.point u ≠ Set.univ → ∃ s A,
      code '' winners C.point u = box s A ∧ A.card < C.poly.dim) :
    BoxBoundary (C.lab code) := by
  intro F hF
  obtain ⟨u, hu, he⟩ := C.winners_of_face code F hF
  obtain ⟨s, A, ha, hc⟩ := h u hu
  exact ⟨s, A, he.trans ha, hc⟩

variable [Fintype I]

/-- Count a proper rank directly by the available direction sets at each
original label. -/
theorem incidence (hb : BoxBoundary (C.lab code)) (hd : 2 ≤ C.poly.dim)
    {k : ℕ} (hk : k < C.poly.dim) :
    ∑ v : L, (directions (C.lab code) (code v) k).card = faceNumber C.poly k * 2 ^ k := by
  rw [← sum_directions _ hb hd hk]
  exact Fintype.sum_equiv C.equiv _ _ fun v => by rw [lab_equiv]

end PolytopeGeometry.Configuration

end
end Papers.arxiv_2612_40165
