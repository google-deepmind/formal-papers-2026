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

public import Papers.HeineShephard.Five.CoordinateChart

/-!
# Finite codes for the tests of §5.3

Each face carries a list of integer cone inequalities and a coordinate
projection. The same projection and change of units apply to every test
polytope, including tests on which the face degenerates.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials BodySupport

namespace GridAlgorithm

variable {d : ℕ}

namespace Chart

/-- Choose a projection of largest dimension among those with positive content. -/
def best (V : Points d) : Chart d :=
  (((choices d).filter fun c => 0 < c.content V).argmax dim).getD ⟨0, Fin.elim0⟩

theorem best_spec {V : Points d} {Q : Fan d} {F : Q.Face} (h : intHull V = F.val) :
    (best V).dim = finrank ℝ F.directions ∧ Set.InjOn (best V).proj F.directions := by
  obtain ⟨c, hc, hp, hd⟩ := canonical h
  let L := (choices d).filter fun c => 0 < c.content V
  have hc' : c ∈ L := List.mem_filter.mpr ⟨hc, decide_eq_true hp⟩
  have hb : best V ∈ L.argmax dim := by
    change (L.argmax dim).getD _ ∈ L.argmax dim
    cases he : L.argmax dim with
    | none => exact (List.ne_nil_of_mem hc' (List.argmax_eq_none.mp he)).elim
    | some a => rfl
  have hle := List.le_of_mem_argmax hc' hb
  have hb' : 0 < (best V).content V :=
    of_decide_eq_true (List.mem_filter.mp (List.argmax_mem hb)).2
  have hs := projection_onto _ h hb'
  have hr := LinearMap.finrank_le_finrank_of_surjective hs
  have he : finrank ℝ F.directions = finrank ℝ (Space (best V).dim) := by
    exact le_antisymm (by simpa [hd] using hle) hr
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  refine ⟨by simpa using he.symm, ?_⟩
  intro x hx y hy hxy
  exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

end Chart

/-- The two finite ingredients needed to evaluate a face on any list. -/
structure FaceCode (d : ℕ) where
  /-- Integer rows specifying nonnegativity in the dual variables. -/
  rows : Points d
  /-- A projection injective on the face directions. -/
  chart : Chart d

namespace FaceCode

/-- The codimension of the face. -/
def j (C : FaceCode d) := d - C.chart.dim

/-- One common supporting point for the entire cone of the face. -/
def piece (C : FaceCode d) (L : Points d) : Fin d → ℤ :=
  (select C.rows L).headD 0

/-- Projected volume of a test face, with point volume one in dimension zero. -/
def mass (C : FaceCode d) (L : Points d) : ℚ := C.chart.content (select C.rows L)

/-- Semantic specification of the code. The unit factor is quantified
before the test polytope, and support is required up to the cone boundary. -/
def Represents (C : FaceCode d) {Q : Fan d} (F : Q.Face) : Prop :=
  C.j = F.j ∧ (∀ u, Allowed C.rows u ↔ u ∈ F.cone) ∧
  ∃ a : ℝ, 0 < a ∧ ∀ (P : Body d) (L : Points d), Q.IsTest P →
    (P : Set (Space d)) = intHull L →
      ((C.mass L : ℝ) = a * F.faceVolume P ∧
        ∀ u ∈ F.cone, support P u = u (latticeCast d (C.piece L)))

/-- Code obtained by comparing each generator of the face with the
generators of the ambient polytope. -/
def ofList (L V : Points d) : FaceCode d := ⟨(differences V L).dedup, Chart.best V⟩

theorem ofList_correct {Q : Fan d} {L : Points d} (hL : (Q.body : Set (Space d)) = intHull L)
    (F : Q.Face) : (ofList L (cut L F.normal)).Represents F := by
  let V := cut L F.normal
  let c := Chart.best V
  obtain ⟨hd, hi⟩ := Chart.best_spec (cut_hull hL F)
  have hc (u : Normal d) :
      Allowed (differences (cut L F.normal) L).dedup u ↔ u ∈ F.cone := by
    rw [← cut_cone hL F]
    simp only [Allowed, List.mem_dedup]
  refine ⟨congrArg (d - ·) hd, hc, ?_⟩
  have he : finrank ℝ F.directions = finrank ℝ (Space c.dim) := by simpa [c, V] using hd.symm
  obtain ⟨a, ha, hv⟩ := Fan.Face.projected_volume volume hi he
  refine ⟨a, ha, fun P A hP hA => ⟨?_, fun _ hu => selected_piece hc hA hP hu⟩⟩
  change (c.content (select (differences (cut L F.normal) L).dedup A) : ℝ) = _
  rw [Chart.content_correct c (selection_nonempty hc hA hP), selected_hull hc hA hP]
  exact hv P hP

end FaceCode

/-- The finite list of all nonzero cones, together with the projected volume units. -/
def faceList (d s : ℕ) : List (FaceCode d) :=
  (faceSublists (zonotope d s)).map (FaceCode.ofList (zonotope d s))

theorem faceList_correct {s : ℕ} (hs : 0 < s) :
    ∃ e : (gridFan d hs).Face ≃ Fin (faceList d s).length,
      ∀ F, ((faceList d s).get (e F)).Represents F := by
  have hL : ((gridFan d hs).body : Set (Space d)) = intHull (zonotope d s) :=
    zonotope_correct hs
  obtain ⟨f, hf⟩ := face_indices hL
  let e := f.trans (finCongr (show (faceSublists (zonotope d s)).length =
    (faceList d s).length by simp [faceList]))
  refine ⟨e, fun F => ?_⟩
  have he : (faceList d s).get (e F) = FaceCode.ofList (zonotope d s)
      ((faceSublists (zonotope d s)).get (f F)) := by
    simp [e, faceList]
    rfl
  rw [he, hf]
  exact FaceCode.ofList_correct hL F

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
