/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46CertifiedCone

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Certifying both quantitative bounds by 36 vertex tests

The only external input is the base table enclosure for the optimizer
and seventeen normalized interpolation polynomials. Both the construction
of the vertex boxes and the cone checks on those boxes are kernel proofs.
-/

namespace Paper46CertifiedBoxes

open Finset Polynomial Paper46Simplex Paper46Weights Paper46Bounds Paper46Witness
open Paper46Rows Paper46Closure Paper46Composition Paper46Factor Paper46Limits
open Paper46Origins Paper46CertifiedCone

private abbrev Table := Fin 6 → Fin 18 → ℕ

private def sum6 (f : Fin 6 → ℤ) := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

private def endpt (L U : Table) (j : Fin 18) (i : Fin 6) : ℤ :=
  sum6 fun k => basis i k * (if 0 ≤ basis i k then intRows L k j else intRows U k j)

private def extent (L U : Table) (j : Fin 18) (i : Fin 6) : ℤ :=
  max (-(endpt L U j i)) (endpt U L j i)

private def checkVertex (L U : Table) (j : Fin 18) : Prop :=
  let a := endpt L U j 0
  let m := extent L U j
  0 < a ∧ 100 * m 1 ≤ 13 * a ∧ 100 * m 2 ≤ 3 * a ∧ 200 * m 3 ≤ a ∧
  16 * (m 1) ^ 2 + 320 * (m 2) ^ 2 + 4096 * (m 3) ^ 2 + 36864 * (m 4) ^ 2 < a * endpt L U j 5

private theorem check_slope (j : Fin 18) : checkVertex slopeLower slopeUpper j := by
  unfold checkVertex
  fin_cases j <;> decide +kernel

private theorem check_uniform (j : Fin 18) : checkVertex uniformLower uniformUpper j := by
  unfold checkVertex
  fin_cases j <;> decide +kernel

noncomputable section

private lemma sum6_eq (f : Fin 6 → ℤ) : sum6 f = ∑ k, f k := by
  simp [sum6, Fin.sum_univ_succ]

private lemma endpoint_bounds {w : Fin 6 → ℝ} {L U : Table} {j : Fin 18}
    (b : ∀ k, (intRows L k j : ℝ) ≤ w k ∧ w k ≤ (intRows U k j : ℝ)) (i : Fin 6) :
    (endpt L U j i : ℝ) ≤ frame w i ∧ frame w i ≤ (endpt U L j i : ℝ) := by
  simp only [endpt, sum6_eq, Int.cast_sum, frame]
  constructor
  · refine sum_le_sum fun k _ => ?_
    rw [Int.cast_mul]
    by_cases h : 0 ≤ basis i k
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (b k).1 (by exact_mod_cast h)
    · rw [ite_eq_right h]
      exact mul_le_mul_of_nonpos_left (b k).2 (by exact_mod_cast (le_of_not_ge h))
  · refine sum_le_sum fun k _ => ?_
    rw [Int.cast_mul]
    by_cases h : 0 ≤ basis i k
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (b k).2 (by exact_mod_cast h)
    · rw [ite_eq_right h]
      exact mul_le_mul_of_nonpos_left (b k).1 (by exact_mod_cast (le_of_not_ge h))

private lemma good_of_vertex {w : Fin 6 → ℝ} {L U : Table} {j : Fin 18}
    (b : ∀ k, (intRows L k j : ℝ) ≤ w k ∧ w k ≤ (intRows U k j : ℝ))
    (h : checkVertex L U j) : Good (frame w) := by
  obtain ⟨hp, hx, hy, hz, hm⟩ := h
  let m : Fin 6 → ℝ := fun i => (extent L U j i : ℝ)
  let a : ℝ := endpt L U j 0
  have ha : 0 < a := by unfold a; exact_mod_cast hp
  have h0 : a ≤ frame w 0 := (endpoint_bounds b 0).1
  have he (i : Fin 6) : |frame w i| ≤ m i := by
    obtain ⟨hl, hu⟩ := endpoint_bounds b i
    unfold m extent
    rw [Int.cast_max, Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_neg hl).trans (le_max_left _ _))),
      hu.trans (le_max_right _ _)⟩
  have hx' : 100 * m 1 ≤ 13 * a := by unfold m a; exact_mod_cast hx
  have hy' : 100 * m 2 ≤ 3 * a := by unfold m a; exact_mod_cast hy
  have hz' : 200 * m 3 ≤ a := by unfold m a; exact_mod_cast hz
  have hsq (i : Fin 6) : frame w i ^ 2 ≤ m i ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  have hm' : 16 * (m 1) ^ 2 + 320 * (m 2) ^ 2 + 4096 * (m 3) ^ 2 + 36864 * (m 4) ^ 2 <
      a * (endpt L U j 5 : ℝ) := by unfold m a; exact_mod_cast hm
  have hl : 0 < (endpt L U j 5 : ℝ) :=
    pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hm') ha.le
  refine ⟨ha.trans_le h0, ?_, ?_, ?_, ?_⟩
  · linarith only [hx', h0, he 1]
  · linarith only [hy', h0, he 2]
  · linarith only [hz', h0, he 3]
  · have hh := hm'.trans_le (mul_le_mul h0 (endpoint_bounds b 5).1 hl.le (ha.trans_le h0).le)
    linarith only [hh, hsq 1, hsq 2, hsq 3, hsq 4]

theorem slope_positive {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h)
    {a : Fin 18 → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    0 < obstruction (blend (slopeVertices x h) a) := by
  refine blend_pos ha hs (s := slopeScale) (by norm_num [slopeScale]) fun i => ?_
  exact good_of_vertex (fun k => slope_bounds hb k i) (check_slope i)

theorem uniform_positive {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h)
    {a : Fin 18 → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    0 < obstruction (blend (uniformVertices x h) a) := by
  refine blend_pos ha hs (s := uniformScale) (by norm_num [uniformScale]) fun i => ?_
  exact good_of_vertex (fun k => uniform_bounds hb k i) (check_uniform i)

/-- The slope comparison uses only admissibility at the contacts. -/
theorem slope_gap {x : Fin 17 → ℝ} (hm : StrictMono x) (hx : ∀ i, 0 < x i)
    {h : ℝ[X]} (hd : h.natDegree ≤ 16) (hc : ∀ i, (oddPoly h).eval (x i) = target i)
    (hb : BaseBounds x h) {g : ℝ[X]} (hg : g.natDegree ≤ 16)
    (hr : ∀ i, (oddPoly g).eval (x i) ∈ Set.Icc (0 : ℝ) 1) (hz : obstruction g = 0) :
    (derivative (oddPoly g)).eval 0 + 9 / 200 < (derivative (oddPoly h)).eval 0 := by
  rw [add_comm, ← lt_sub_iff_add_lt]
  refine lt_of_not_ge fun hsmall => ?_
  obtain ⟨a, ha, hsum, he⟩ := slope_simplex hm hx hd hg hc hr hsmall
  have hpos := slope_positive hb ha hsum
  rw [he, hz] at hpos
  exact lt_irrefl _ hpos

/-- No range hypothesis on the comparison polynomial is required. -/
theorem uniform_gap {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (Paper46Bridge.center Paper46Scalar.D Paper46Scalar.scaledCenter)
      (1 / (2 : ℝ) ^ 100))
    {h : ℝ[X]} (hd : h.natDegree ≤ 16) (hb : BaseBounds (contact z) h)
    {g : ℝ[X]} (hg : g.natDegree ≤ 16) (hzero : obstruction g = 0) :
    100001 / 8000000 < uniformError h g := by
  refine lt_of_not_ge fun hsmall => ?_
  have hcont : Continuous fun t => |(oddPoly g).eval t - (oddPoly h).eval t| :=
    ((oddPoly g).continuous.sub (oddPoly h).continuous).abs
  have hclose (i : Fin 17) :
      |(oddPoly g).eval (contact z i) - (oddPoly h).eval (contact z i)| ≤ 100001 / 8000000 := by
    obtain ⟨hi, hi'⟩ := (contact_geometry z hz).2 i
    have hmem : contact z i ∈ Set.Icc (0 : ℝ) 1 := ⟨hi.le, hi'⟩
    exact (le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn)
      ⟨contact z i, hmem, rfl⟩).trans hsmall
  obtain ⟨a, ha, hsum, he⟩ := enlarged_simplex hz hd hg hclose
  have hpos := uniform_positive hb ha hsum
  rw [he, hzero] at hpos
  exact lt_irrefl _ hpos

private theorem zero_output : FourWrites ExtendedWrite 0 := by
  have hw (u v : ℝ[X]) : PolarWrite u v 0 u :=
    ⟨Or.inl rfl, 0, 0, 0, u, Or.inl rfl, by simp⟩
  exact extended_four_of_polar
    ⟨0, 0, X, 0, 0, 0, 0, 0, by simp, hw X 0, hw 0 X, hw 0 0, hw 0 0⟩

theorem uniform_infimum {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (Paper46Bridge.center Paper46Scalar.D Paper46Scalar.scaledCenter)
      (1 / (2 : ℝ) ^ 100))
    {h : ℝ[X]} (hd : h.natDegree ≤ 16) (hb : BaseBounds (contact z) h) :
    1 / 80 < sInf (uniformError h '' {g : ℝ[X] | FourWrites ExtendedWrite g}) := by
  have he : (1 : ℝ) / 80 < 100001 / 8000000 := by norm_num
  refine he.trans_le (le_csInf ⟨_, 0, zero_output, rfl⟩ ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact (uniform_gap hz hd hb (four_writes_natDegree_le hg)
    (obstruction_vanishes_four_writes hg)).le

end
end Paper46CertifiedBoxes

end

end Papers.other_five_squarings
