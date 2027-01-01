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

public import Papers.HeineShephard.Three.SegmentChains
public import Papers.HeineShephard.Three.Sphere

/-!
# The centrally symmetric case of the ordered Gram criterion

The central symmetral of a polygon has the mixed areas of the sum of its
centered edge segments, halved. This gives common generators for any finite
tuple of symmetrals. First compress with the ambient size bound to pass to
arbitrary compact convex sets, then compress again with the actual rank.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter
open scoped Pointwise Topology
namespace Papers.HeineShephard.Planar

open VolumePolynomials VolumePolynomials.PolytopeGeometry
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner Plucker

variable {n k : ℕ} {B : Mat n}

/-- Reflection in a center fixes the set. Equivalently, its negative is
its translate by minus twice the center. -/
def CentrallySymmetric (P : PlanarBody) : Prop :=
  ∃ c : Point, (-1 : ℝ) • P = translateBody ((-2 : ℝ) • c) P

/-- A realization by centrally symmetric compact convex sets. -/
def SymmetricRealized (B : Mat n) : Prop :=
  ∃ K : Tuple n, (∀ i, CentrallySymmetric (K i)) ∧ mixedMatrix K = B

private theorem neg_segment (u : Point) : (-1 : ℝ) • segmentBody u = segmentBody u := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_smul]
  change (-1 : ℝ) • centeredSegment u = centeredSegment u
  ext x
  constructor
  · rintro ⟨_, ⟨t, ⟨ht, ht'⟩, rfl⟩, rfl⟩
    exact ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    exact ⟨(-t) • u, ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩, by simp⟩

theorem SegmentDirections.symmetric (h : SegmentDirections B k) : SymmetricRealized B := by
  obtain ⟨u, V, _, he⟩ := h.sums
  refine ⟨_, fun i => ⟨0, ?_⟩, he⟩
  rw [smul_zero, translateBody_zero, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm, ← smul_smul, neg_segment]

private theorem polygon_of_finiteHull (P : PlanarBody) (h : IsFiniteHull (P : Set Point)) :
    Polygon P := by
  rcases (measureReal_nonneg (μ := volume) (s := (P : Set Point))).eq_or_lt with hz | hp
  · obtain ⟨a, b, he⟩ := segment_of_zero_area P hz.symm
    have ht : P = translateBody a
        (translateBody ((1 / 2 : ℝ) • (b - a)) (segmentBody (b - a))) := by
      apply ConvexBody.ext
      rw [he, segment_eq_image', coe_translateBody]
      have hv : segment ℝ a b = a +ᵥ originSegment (b - a) := by
        rw [segment_eq_image', originSegment, ← Set.image_vadd, Set.image_image]
        rfl
      rw [segment_eq_image'] at hv
      rw [hv, originSegment_eq_translate_centered]
      rfl
    obtain ⟨r, e, hr⟩ := polygon_seg (b - a)
    rw [ht]
    exact ⟨r, e, (hr.translate _).translate _⟩
  exact exists_representation P h hp

private def symmetral (P : PlanarBody) := (1 / 2 : ℝ) • (P + (-1 : ℝ) • P)

private theorem symmetral_test {P : PlanarBody} (h : CentrallySymmetric P) (A : PlanarBody) :
    mixedArea volume A (symmetral P) = mixedArea volume A P := by
  obtain ⟨c, hc⟩ := h
  rw [symmetral, mixedArea_smul_right _ _ _ (by norm_num), mixedArea_add_right, hc,
    mixedArea_translate_right]
  ring

private theorem reflected {r : ℕ} {P : PlanarBody} {e : Fin r → Point}
    (h : Represents P e) : Represents ((-1 : ℝ) • P) (fun u => -e u) := by
  have he (x : Point) : frame (-1, 0) (0, -1) x = -x := by
    ext <;> simp [frame_apply]
  have hm : mapBody (frame (-1, 0) (0, -1)) P = (-1 : ℝ) • P := by
    apply ConvexBody.ext
    rw [coe_mapBody, ConvexBody.coe_smul]
    exact Set.image_congr fun x _ => by rw [he, neg_one_smul]
  simpa only [hm, he] using represents_frame h (-1, 0) (0, -1) (by norm_num [determinant])

private theorem symmetral_sum {r : ℕ} {P : PlanarBody} {e : Fin r → Point}
    (h : Represents P e) (A : PlanarBody) :
    mixedArea volume A (symmetral P) =
      mixedArea volume A (∑ u, (1 / 2 : ℝ) • segmentBody (e u)) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ha : M A P + M A ((-1 : ℝ) • P) = ∑ u, M A (segmentBody (e u)) := by
    rw [M_rep h, M_rep (reflected h), ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (M_seg _ _).symm
  simp only [M, ← mul_sum] at ha
  rw [symmetral, mixedArea_smul_right _ _ _ hp, mixedArea_add_right, mixedArea_sum_right]
  simp_rw [mixedArea_smul_right _ _ _ hp, ← mul_sum]
  linarith only [ha]

private theorem finite_directions (K : Tuple n) (h : ∀ i, Polygon (K i)) :
    SegmentDirections (mixedMatrix (symmetral ∘ K)) ((n + 1).choose 2) := by
  classical
  unfold Polygon at h
  choose r e he using h
  let I := Σ i, Fin (r i)
  let f := (Fintype.equivFin I).symm
  let g (s : I) := e s.1 s.2
  let c (i : Fin n) (s : I) : ℝ := if s.1 = i then 1 / 2 else 0
  let u : Fin (Fintype.card I + 1) → Point := Fin.cons 0 (g ∘ f)
  let V : Matrix (Fin n) (Fin (Fintype.card I + 1)) ℝ :=
    Matrix.of fun i => Fin.cons 0 (c i ∘ f)
  have hv (i j) : 0 ≤ V i j := by
    cases j using Fin.cases
    · exact le_rfl
    · simp [V, c]
      split <;> norm_num
  let Q : Tuple n := fun i => ∑ j, V i j • segmentBody (u j)
  have hq (i) : Q i = ∑ a, (1 / 2 : ℝ) • segmentBody (e i a) := by
    unfold Q
    rw [Fin.sum_univ_succ]
    simp only [V, u, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, body_zero_smul,
      zero_add, Function.comp_apply]
    rw [f.sum_comp (fun s => c i s • segmentBody (g s))]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [c, g]
    · intro a _ ha
      simp [c, ha]
    · simp
  apply SegmentDirections.uniform (k := Fintype.card I)
  refine ⟨u, V, hv, ?_⟩
  ext i j
  have hform := form_eq_mixedArea volume (segmentBody ∘ u) (V i) (V j) (hv i) (hv j)
  rw [form_apply] at hform
  erw [gram_apply, pairing_sum, hform]
  change mixedArea volume (symmetral (K i)) (symmetral (K j)) = mixedArea volume (Q i) (Q j)
  rw [hq, hq, symmetral_sum (he j), mixedArea_symm volume (symmetral (K i)),
    symmetral_sum (he i), mixedArea_symm]

private theorem symmetral_directions (K : Tuple n) :
    SegmentDirections (mixedMatrix (symmetral ∘ K)) ((n + 1).choose 2) := by
  obtain ⟨P, hP, hlim⟩ := mem_closure_iff_seq_limit.mp
    (dense_finiteHullBodyTuples (E := Point) n K)
  have hc : Continuous (fun Q : Tuple n => symmetral ∘ Q) := by
    apply continuous_pi
    intro i
    simp only [Function.comp_apply, symmetral]
    fun_prop
  apply SegmentDirections.of_tendsto
    ((continuous_mixedMatrix.comp hc).continuousAt.tendsto.comp hlim)
  exact Eventually.of_forall fun l => finite_directions (P l)
    (fun i => polygon_of_finiteHull _ (hP l i))

/-- The paragraph on page 9, with the bound on common *unoriented* directions.
There are at most `(r + 1).choose 2 + 1` segment generators. The zero matrix
can use a single zero generator. -/
theorem symmetric_directions :
    SymmetricRealized B ↔ SegmentDirections B ((B.rank + 1).choose 2) := by
  refine ⟨?_, SegmentDirections.symmetric⟩
  rintro ⟨K, hK, rfl⟩
  have he : mixedMatrix (symmetral ∘ K) = mixedMatrix K := by
    ext i j
    rw [mixedMatrix_apply, mixedMatrix_apply, Function.comp_apply, Function.comp_apply,
      symmetral_test (hK j), mixedArea_symm, symmetral_test (hK i), mixedArea_symm]
  have hd := symmetral_directions K
  rw [he] at hd
  exact hd.compress

/-- A single nondecreasing block with no mean constraint is necessary and
sufficient for a nonzero centrally symmetric realization. -/
theorem one_block_criterion (hne : B ≠ 0) :
    SymmetricRealized B ↔ ∃ k ≤ (B.rank + 1).choose 2, OneBlockGram B k := by
  constructor
  · intro h
    obtain ⟨l, hl, ⟨D⟩⟩ := (symmetric_directions.mp h).chain
    exact ⟨l, hl, D.gram hne⟩
  · rintro ⟨l, _, h⟩
    exact h.directions.symmetric

end Papers.HeineShephard.Planar

end

end
