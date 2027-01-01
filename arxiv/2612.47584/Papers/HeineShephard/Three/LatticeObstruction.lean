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

public import Papers.HeineShephard.Three.Lattice
public import Papers.HeineShephard.PlanarRealization.DegenerateProbes
public import Papers.HeineShephard.VolumePolynomial.PolyhedralBasis

/-!
# Strict triangle inequalities without a lattice realization (§3.3)

The first two polygons in the example must have doubled areas below one.
Their lattice chords are therefore collinear. Each resulting segment has
a probe of width one. The determinant relation with these probes rules out
the prescribed widths modulo two and modulo three.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Planar.Lattice

open MeasureTheory Plucker Probes VolumePolynomials
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges

variable {A B C : PlanarBody}

private theorem vec_sub (p q : ℤ × ℤ) : vec (p - q) = vec p - vec q := by
  ext <;> simp [vec]

private theorem vertex (h : IsPolygon A) (u : Point) :
    ∃ p, vec p ∈ A ∧ Hits A (vec p) u := by
  obtain ⟨S, he, hi⟩ := h
  have hn := A.nonempty
  rw [he, convexHull_nonempty_iff, Finset.coe_nonempty] at hn
  obtain ⟨x, hx, hm⟩ := S.exists_max_image (normal u) hn
  obtain ⟨p, rfl⟩ := hi x hx
  have hp : vec p ∈ A := by
    change vec p ∈ (A : Set Point)
    rw [he]
    exact subset_convexHull ℝ _ hx
  exact ⟨p, hp, (hits_iff hp).mpr (hull_le he hm)⟩

private theorem extreme (h : IsPolygon A) (u : Point) :
    ∃ p q, vec p ∈ A ∧ vec q ∈ A ∧
      normal u (vec p - vec q) = M A (PlanarCorner.segmentBody u) := by
  obtain ⟨p, hp, he⟩ := vertex h u
  obtain ⟨q, hq, hf⟩ := vertex h (-u)
  unfold Hits at he hf
  rw [normal_neg, neg_apply] at hf
  exact ⟨p, q, hp, hq, by rw [map_sub, M_seg, he, sub_eq_add_neg, hf]⟩

private theorem chord_bound {p q r s : Point} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hs : s ∈ A) : |determinant (p - q) (r - s)| ≤ M A A := by
  rw [← M_seg_seg, ← mixed_segment, M_comm, ← mixed_segment]
  unfold M mixedArea
  refine mul_le_mul_of_nonneg_left
    (mixedVolume_mono_all volume (n := 1) PlanarCorner.plane_finrank _ _ ?_) (by norm_num)
  intro i
  fin_cases i
  · exact A.convex.segment_subset hs hr
  · exact A.convex.segment_subset hq hp

private theorem small_segment (h : IsPolygon A) (ha : M A A < 1) :
    ∃ p q, A = segmentBody (vec p) (vec q) := by
  by_cases hs : (A : Set Point).Subsingleton
  · obtain ⟨p, hp, _⟩ := vertex h 0
    refine ⟨p, p, ConvexBody.ext ?_⟩
    rw [coe_segmentBody, segment_same]
    exact Set.Subset.antisymm (fun _ hx => hs hx hp) (Set.singleton_subset_iff.mpr hp)
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hs
  obtain ⟨w, hw⟩ := exists_unit_frame (sub_ne_zero.mpr hxy)
  obtain ⟨p, q, hp, hq, he⟩ := extreme h w
  have hw' : 0 < normal w (vec p - vec q) := by
    have hu := Chord.upper (A := A) (v := x - y) ⟨x, hx, y, hy, rfl⟩ w
    rw [he]
    apply lt_of_lt_of_le _ hu
    rw [show normal w (x - y) = determinant (x - y) w by
      rw [normal_apply, determinant]; ring, hw]
    exact zero_lt_one
  have hn : vec p - vec q ≠ 0 := fun h0 => by rw [h0, map_zero] at hw'; exact lt_irrefl _ hw'
  refine ⟨q, p, ConvexBody.ext (Set.Subset.antisymm ?_ (A.convex.segment_subset hq hp))⟩
  obtain ⟨S, hS, hlat⟩ := h
  rw [hS, coe_segmentBody]
  apply convexHull_min _ (convex_segment _ _)
  intro z hz
  obtain ⟨r, rfl⟩ := hlat z hz
  have hr : vec r ∈ A := by
    change vec r ∈ (A : Set Point)
    rw [hS]
    exact subset_convexHull ℝ _ hz
  have hd : determinant (vec p - vec q) (vec r - vec q) = 0 := by
    have hi := lt_of_le_of_lt (chord_bound hp hq hr hq) ha
    rw [← vec_sub, ← vec_sub, det_cast] at hi ⊢
    have hj : |det (p - q) (r - q)| < 1 := by exact_mod_cast hi
    rw [abs_lt] at hj
    have : det (p - q) (r - q) = 0 := by omega
    rw [this, Int.cast_zero]
  obtain ⟨a, hcol⟩ := collinear hn hd
  have hup := Chord.upper (A := A) (v := vec r - vec q) ⟨_, hr, _, hq, rfl⟩ w
  have hlo := Chord.upper (A := A) (v := vec p - vec r) ⟨_, hp, _, hr, rfl⟩ w
  rw [hcol, map_smul, smul_eq_mul, ← he] at hup
  rw [show vec p - vec r = vec p - vec q - (vec r - vec q) by abel,
    hcol, map_sub, map_smul, smul_eq_mul, ← he] at hlo
  rw [segment_eq_image']
  exact ⟨a, ⟨nonneg_of_mul_nonneg_left (by linarith only [hlo]) hw',
    le_of_mul_le_mul_right (by simpa only [one_mul] using hup) hw'⟩,
    by dsimp only; rw [← hcol, add_sub_cancel]⟩

private theorem forced (h : IsPolygon A) (hab : M A B = 6) (hac : M A C = 1)
    (hbc : 12 < M B C) : ∃ p, ∀ T, M A T = M (PlanarCorner.segmentBody (vec p)) T := by
  have hK : Realized (mixedMatrix (![A, B, C] : Tuple 3)) := ⟨_, rfl⟩
  have hi := hK.plucker 0 0 1 2
  simp only [mixedMatrix_apply] at hi
  change mixedArea volume A A * mixedArea volume B C ≤
    mixedArea volume A B * mixedArea volume A C +
      mixedArea volume A C * mixedArea volume A B at hi
  have hm : M A A * M B C ≤ 2 * M A B * M A C := by unfold M; linarith only [hi]
  rw [hab, hac] at hm
  obtain ⟨p, q, he⟩ := small_segment h
    (lt_of_mul_lt_mul_right (by linarith only [hm, hbc]) (M_nonneg B C))
  exact ⟨q - p, fun T => by rw [he, mixed_segment, vec_sub]⟩

private theorem width (h : IsPolygon A) (p : ℤ × ℤ) :
    ∃ v, Chord A (vec v) ∧ (det p v : ℝ) = M A (PlanarCorner.segmentBody (vec p)) := by
  obtain ⟨r, s, hr, hs, he⟩ := extreme h (vec p)
  refine ⟨s - r, ⟨_, hs, _, hr, vec_sub _ _⟩, ?_⟩
  rw [← he, ← det_cast, vec_sub]
  simp only [determinant, normal_apply, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem relation (p q v w : ℤ × ℤ) :
    det p q * det v w + det p w * det q v = det p v * det q w := by
  unfold det
  ring

private theorem impossible : ¬ Realizable 6 1 15 14 1 35 := by
  rintro ⟨A, B, C, D, ha, hb, hc, hd, hab, hac, had, hbc, hbd, _⟩
  norm_num at hab hac had hbc hbd
  obtain ⟨p, hp⟩ := forced ha hab hac (by rw [hbc]; norm_num)
  obtain ⟨q, hq⟩ := forced hb ((M_comm _ _).trans hab) hbd (by rw [had]; norm_num)
  rw [hp, M_comm, hq, M_comm, M_seg_seg, det_cast] at hab
  rw [hp, M_comm] at hac
  rw [hq, M_comm] at hbc hbd
  obtain ⟨u, _, hu⟩ := width hc p
  obtain ⟨v, hv, hev⟩ := width hc q
  obtain ⟨w, _, hw⟩ := width hd q
  have h₁ : |det p q| = 6 := by exact_mod_cast hab
  have h₂ : det p u = 1 := by exact_mod_cast hu.trans hac
  have h₃ : det q v = 14 := by exact_mod_cast hev.trans hbc
  have h₄ : det q w = 1 := by exact_mod_cast hw.trans hbd
  have hl : |det p v| ≤ 1 := by
    have ht := abs_le.mpr ⟨hv.lower (vec p), hv.upper (vec p)⟩
    rw [hac, show normal (vec p) (vec v) = -determinant (vec p) (vec v) by
      unfold determinant; rw [normal_apply]; ring, abs_neg, det_cast] at ht
    exact_mod_cast ht
  rw [abs_le] at hl
  have hr := relation p q v w
  have hs := relation p q v u
  rw [h₃, h₄] at hr
  rw [h₃, h₂] at hs
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 6) |>.mp h₁ with h | h <;> rw [h] at hr hs
  all_goals
    have hz : det p v = 0 := by omega
    rw [hz] at hs
    omega

/-- All three triangle inequalities may be strict with no lattice realization. -/
theorem strict_counterexample :
    (6 : ℕ) * 35 < 1 * 1 + 15 * 14 ∧ 1 * 1 < 6 * 35 + 15 * 14 ∧
      15 * 14 < 6 * 35 + 1 * 1 ∧ ¬ Realizable 6 1 15 14 1 35 :=
  ⟨by decide, by decide, by decide, impossible⟩

end Papers.HeineShephard.Planar.Lattice
