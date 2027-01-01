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

public import Mathlib.Data.Int.GCD
public import Papers.HeineShephard.PlanarRealization.Width
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients

/-!
# Integral mixed areas on the boundary of the triangle inequalities (§3.3)

The Plücker relation gives four integral segment generators. Divide
the first row by its gcd and take a Bézout combination of the resulting
primitive row to recover the other coordinates. The zero row is allowed.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Planar.Lattice

open MeasureTheory Plucker VolumePolynomials
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm

/-- Inclusion of the plane lattice. -/
def vec (p : ℤ × ℤ) : Point := (p.1, p.2)

/-- Oriented area of an integral parallelogram. -/
def det (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

theorem det_cast (p q : ℤ × ℤ) : determinant (vec p) (vec q) = (det p q : ℝ) := by
  simp [vec, det, determinant]

/-- Convex hull of a nonempty finite set of lattice points, allowing segments and points. -/
def IsPolygon (A : PlanarBody) : Prop :=
  ∃ S : Finset Point, (A : Set Point) = convexHull ℝ (S : Set Point) ∧
    ∀ x ∈ S, ∃ p, vec p = x

/-- The prescribed integers are twice the mixed areas in order 12, 13, 14, 23, 24, 34.
No condition is imposed on the four ordinary areas. -/
def Realizable (a b c d e f : ℕ) : Prop :=
  ∃ A B C D : PlanarBody, IsPolygon A ∧ IsPolygon B ∧ IsPolygon C ∧ IsPolygon D ∧
    M A B = a ∧ M A C = b ∧ M A D = c ∧ M B C = d ∧ M B D = e ∧ M C D = f

theorem mixed_segment (a b : Point) (B : PlanarBody) :
    M (segmentBody a b) B = M (PlanarCorner.segmentBody (b - a)) B := by
  have he (v : Point) : PlanarCorner.segmentBody v =
      translateBody ((-(1 / 2) : ℝ) • v) (segmentBody 0 v) := by
    apply ConvexBody.ext
    change centeredSegment v = _
    rw [centeredSegment_eq_translate, translateBody, ConvexBody.coe_add, coe_pointBody,
      coe_segmentBody, segment_eq_image]
    simp only [smul_zero, zero_add]
    rfl
  have ht : segmentBody a b = translateBody a (segmentBody 0 (b - a)) := by
    rw [translate_segmentBody, add_zero, add_sub_cancel]
  rw [ht, he, M_comm, M_comm _ B, M, M, mixedArea_translate_right, mixedArea_translate_right]

private theorem bar (v : ℤ × ℤ) : IsPolygon (segmentBody 0 (vec v)) := by
  classical
  refine ⟨{0, vec v}, by simp [convexHull_pair], ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨0, by simp [vec]⟩
  · exact ⟨v, rfl⟩

private theorem bar_value {v w : ℤ × ℤ} {m : ℕ} (h : det v w = m) :
    M (segmentBody 0 (vec v)) (segmentBody 0 (vec w)) = m := by
  rw [mixed_segment, M_comm, mixed_segment, M_comm, sub_zero, sub_zero, M_seg_seg,
    det_cast, h, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem primitive_row {a b c : ℕ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ g r s t u v w : ℤ, g ≠ 0 ∧ g * r = a ∧ g * s = b ∧ g * t = c ∧
      r * u + s * v + t * w = 1 := by
  let m := a.gcd b
  let k := m.gcd c
  have hk : (k : ℤ) ≠ 0 := by
    simp only [k, m, ne_eq, Nat.cast_eq_zero, Nat.gcd_eq_zero_iff]
    tauto
  obtain ⟨r, hr⟩ := dvd_trans (Nat.gcd_dvd_left m c) (Nat.gcd_dvd_left a b)
  obtain ⟨s, hs⟩ := dvd_trans (Nat.gcd_dvd_left m c) (Nat.gcd_dvd_right a b)
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right m c
  have ha : (k : ℤ) * r = a := by exact_mod_cast hr.symm
  have hb : (k : ℤ) * s = b := by exact_mod_cast hs.symm
  have hc : (k : ℤ) * t = c := by exact_mod_cast ht.symm
  refine ⟨k, r, s, t, a.gcdA b * m.gcdA c, a.gcdB b * m.gcdA c, m.gcdB c, hk,
    ha, hb, hc, ?_⟩
  apply mul_left_cancel₀ hk
  rw [mul_one, mul_add, mul_add, ← mul_assoc, ← mul_assoc (k : ℤ) (s : ℤ),
    ← mul_assoc (k : ℤ) (t : ℤ), ha, hb, hc]
  have hm : (m : ℤ) = a * a.gcdA b + b * a.gcdB b := Nat.gcd_eq_gcd_ab a b
  rw [← mul_assoc, ← mul_assoc (b : ℤ), ← add_mul, ← hm]
  exact (Nat.gcd_eq_gcd_ab m c).symm

private theorem boundary {a b c d e f : ℕ} (h : a * f + c * d = b * e)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Realizable a b c d e f := by
  obtain ⟨g, r, s, t, u, v, w, hg, ha, hb, hc, h1⟩ := primitive_row hn
  have he : r * f + t * d = s * e := by
    apply mul_left_cancel₀ hg
    rw [mul_add, ← mul_assoc, ← mul_assoc g t, ← mul_assoc g s, ha, hb, hc]
    exact_mod_cast h
  refine ⟨_, _, _, _, bar (g, 0), bar (v * d + w * e, r), bar (-u * d + w * f, s),
    bar (-u * e - v * f, t), bar_value ?_, bar_value ?_, bar_value ?_, bar_value ?_,
    bar_value ?_, bar_value ?_⟩
  · simpa [det] using ha
  · simpa [det] using hb
  · simpa [det] using hc
  · simp only [det]
    linear_combination (d : ℤ) * h1 - w * he
  · simp only [det]
    linear_combination (e : ℤ) * h1 + v * he
  · simp only [det]
    linear_combination (f : ℤ) * h1 - u * he

private theorem middle {a b c d e f : ℕ} (h : b * e = a * f + c * d) :
    Realizable a b c d e f := by
  by_cases hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  · exact boundary h.symm hn
  push Not at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  by_cases hd : d ≠ 0 ∨ e ≠ 0
  · obtain ⟨A, B, C, D, ha, hb, hc, hd, hx, hy, hz, hu, hv, hw⟩ :=
      boundary (a := d) (b := e) (c := 0) (d := f) (e := 0) (f := 0)
        (by simp) (by tauto)
    exact ⟨D, A, B, C, hd, ha, hb, hc, (M_comm _ _).trans hz, (M_comm _ _).trans hv,
      (M_comm _ _).trans hw, hx, hy, hu⟩
  push Not at hd
  obtain ⟨rfl, rfl⟩ := hd
  refine ⟨_, _, _, _, bar 0, bar 0, bar (1, 0), bar (0, f), bar_value ?_, bar_value ?_,
    bar_value ?_, bar_value ?_, bar_value ?_, bar_value ?_⟩ <;> simp [det]

/-- Equality in any of the three triangle inequalities suffices for lattice polygons. -/
theorem of_equality {a b c d e f : ℕ}
    (h : a * f = b * e + c * d ∨ b * e = a * f + c * d ∨ c * d = a * f + b * e) :
    Realizable a b c d e f := by
  rcases h with h | h | h
  · obtain ⟨A, C, B, D, ha, hc, hb, hd, hy, hx, hz, hu, hw, hv⟩ :=
      middle (a := b) (b := a) (c := c) (d := d) (e := f) (f := e) h
    exact ⟨A, B, C, D, ha, hb, hc, hd, hx, hy, hz, (M_comm _ _).trans hu, hv, hw⟩
  · exact middle h
  · obtain ⟨A, B, D, C, ha, hb, hd, hc, hx, hz, hy, hv, hu, hw⟩ :=
      middle (a := a) (b := c) (c := b) (d := e) (e := d) (f := f) h
    exact ⟨A, B, C, D, ha, hb, hc, hd, hx, hy, hz, hu, hv, (M_comm _ _).trans hw⟩

end Papers.HeineShephard.Planar.Lattice
