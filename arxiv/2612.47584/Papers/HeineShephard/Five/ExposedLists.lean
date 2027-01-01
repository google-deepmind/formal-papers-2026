/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.FaceClosure

/-!
# Enumerating the nonempty proper faces

No irredundancy assumption is made on the input. The output associates
one sublist to each geometric face. The number of sublists examined
can be much larger than the number of faces.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials BodySupport

namespace GridAlgorithm

variable {d : ℕ}

/-- All closed nonempty proper sublists, without repetitions. -/
def faceSublists (L : Points d) : List (Points d) :=
  (L.sublists.filter fun V =>
    V ≠ [] ∧ V ≠ L ∧ select (differences V L) L = V).dedup

variable {L V : Points d} {Q : Fan d}

theorem face_nontrivial (F : Q.Face) : F.val ≠ (Q.body : Set (Space d)) := by
  intro h
  have ha := affineSpan_eq_top_of_nonempty_interior
    (s := (Q.body : Set (Space d))) (by rw [Q.body.convex.convexHull_eq]; exact Q.full)
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    Q.body.nonempty] at ha
  have hj := F.j_pos
  rw [Fan.Face.j, Fan.Face.directions, h, ha] at hj
  simp at hj

theorem mem_faceSublists (hL : (Q.body : Set (Space d)) = intHull L) :
    V ∈ faceSublists L ↔ ∃ F : Q.Face, cut L F.normal = V := by
  classical
  simp only [faceSublists, List.mem_dedup, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hn, hp, he⟩
    obtain ⟨u, hu, rfl⟩ := expose_closed hn hp he
    let F := Q.face u hu
    have hh : F.normal.toExposed (intHull L) = u.toExposed (intHull L) := by
      rw [← hL, F.normal_exposes]; rfl
    exact ⟨F, by simp only [cut, hh]⟩
  · rintro ⟨F, rfl⟩
    refine ⟨List.filter_sublist, ?_, ?_, cut_closed hL F⟩
    · have h := selection_nonempty (cut_cone hL F) hL Q.test_self
      rwa [cut_closed hL F] at h
    · intro he
      apply face_nontrivial F
      rw [← cut_hull hL F, he, ← hL]

theorem face_indices (hL : (Q.body : Set (Space d)) = intHull L) :
    ∃ e : Q.Face ≃ Fin (faceSublists L).length,
      ∀ F, (faceSublists L).get (e F) = cut L F.normal := by
  have h (F : Q.Face) := List.mem_iff_get.mp
    ((mem_faceSublists hL).mpr (show ∃ G : Q.Face, cut L G.normal = cut L F.normal from
      ⟨F, rfl⟩))
  choose f hf using h
  have hi : Function.Injective f := by
    intro F G he
    apply Subtype.ext
    rw [← cut_hull hL F, ← cut_hull hL G, ← hf, ← hf, he]
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨F, he⟩ := (mem_faceSublists hL).mp (List.get_mem (faceSublists L) i)
    have hnd : (faceSublists L).Nodup := List.nodup_dedup _
    exact ⟨F, hnd.get_inj_iff.mp ((hf F).trans he)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
