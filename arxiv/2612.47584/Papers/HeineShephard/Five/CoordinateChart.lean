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

public import Papers.HeineShephard.Five.IntegerVolume
public import Papers.HeineShephard.Five.ExposedLists
public import Papers.HeineShephard.Five.FaceUnits
public import Papers.HeineShephard.Five.LargeTest

/-!
# Detecting the dimension of a face from projected volumes

The test for a projection is exact also when its target dimension
is zero. Among positive projections the largest dimension is the
dimension of the affine hull.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials BodySupport

namespace GridAlgorithm

variable {d : ℕ}

/-- Projection onto a list of coordinate axes. -/
structure Chart (d : ℕ) where
  /-- Number of coordinates kept. -/
  dim : ℕ
  /-- Indices of the selected coordinates. -/
  axis : Fin dim → Fin d

namespace Chart

/-- All projections onto at most d coordinates. Repetitions are permitted. -/
def choices (d : ℕ) : List (Chart d) :=
  (List.range (d + 1)).flatMap fun m =>
    (RationalHulls.selections fun _ : Fin m => List.finRange d).map (mk m)

theorem mem_choices (c : Chart d) (h : c.dim ≤ d) : c ∈ choices d := by
  refine List.mem_flatMap.mpr ⟨c.dim, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨c.axis, (RationalHulls.mem_selections _ _).mpr
    (fun i => List.mem_finRange _), rfl⟩

/-- Projected volume in ordinary rational coordinates. -/
def content (c : Chart d) (V : Points d) : ℚ :=
  integerVolume (V.map fun x => x ∘ c.axis)

/-- Projection as a continuous linear map. -/
noncomputable def proj (c : Chart d) : Space d →L[ℝ] Space c.dim :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (c.axis i)

theorem content_correct (c : Chart d) {V : Points d} (h : V ≠ []) :
    (c.content V : ℝ) = volume.real (c.proj '' intHull V) := by
  rw [content, integerVolume_correct (by simpa using h)]
  congr 1
  unfold intHull
  change _ = c.proj.toLinearMap '' _
  rw [c.proj.toLinearMap.image_convexHull, Set.image_image]
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

variable {Q : Fan d} {F : Q.Face} {V : Points d}

theorem content_pos (c : Chart d) (h : intHull V = F.val) :
    0 < c.content V ↔ 0 < volume.real (c.proj '' F.val) := by
  have hn : V ≠ [] := by
    intro he
    have hh := F.nonempty
    rw [← h, he] at hh
    simp [intHull] at hh
  rw [← Rat.cast_pos (K := ℝ), content_correct c hn, h]

theorem canonical (h : intHull V = F.val) :
    ∃ c ∈ choices d, 0 < c.content V ∧ c.dim = finrank ℝ F.directions := by
  choose i hi using F.chart_coordinates
  let c : Chart d := ⟨finrank ℝ F.directions, i⟩
  have hdim : c.dim ≤ d := by
    have hj := F.j_pos
    rw [Fan.Face.j] at hj
    exact le_of_lt (Nat.sub_pos_iff_lt.mp hj)
  refine ⟨c, mem_choices c hdim, (content_pos c h).mpr ?_, rfl⟩
  have he : c.proj = F.chart := by
    ext x j
    exact (hi j x).symm
  rw [he, ← F.normal_exposes]
  exact F.positive_of_directions (by rw [F.normal_exposes]; rfl)

theorem projection_onto (c : Chart d) (h : intHull V = F.val) (hp : 0 < c.content V) :
    Function.Surjective (c.proj.toLinearMap.comp F.directions.subtype) := by
  have hv := (content_pos c h).mp hp
  have hc := (F.exposed.convex Q.body.convex).linear_image c.proj.toLinearMap
  have he := (hc.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mp
    ((ENNReal.toReal_pos_iff.mp hv).1)
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (F.nonempty.image _)] at he
  change vectorSpan ℝ (c.proj.toLinearMap.toAffineMap '' F.val) = ⊤ at he
  rw [← AffineMap.map_vectorSpan, LinearMap.toAffineMap_linear] at he
  intro z
  obtain ⟨x, hx, rfl⟩ := (show z ∈ F.directions.map c.proj.toLinearMap from he.symm ▸
    Submodule.mem_top)
  exact ⟨⟨x, hx⟩, rfl⟩

end Chart

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
