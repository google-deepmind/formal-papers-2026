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

public import Papers.other_five_squarings.Paper46Composition

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Circuit-Closure Obstruction for Four-Write Polynomial Circuits

For any polynomial `g : ℝ[X]` with top six coefficients
`(a, b, c, d, e, f) = (g₁₆, g₁₅, g₁₄, g₁₃, g₁₂, g₁₁)`, the homogeneous degree-5
polynomial
`H(g) = 2048 a⁴ f - 1536 a³ (b e + c d) + 1344 a² (b² d + b c²) - 1232 a b³ c + 231 b⁵`
vanishes on every four-write output (without any degree or normal-form hypothesis).
On `g = C a * Q ^ 2` with `Q` monic of degree 8, `H(g) = 4096 a⁵ Δ₃(Q)`.
Continuity of `H` in coefficient space, combined with 17-point Lagrange interpolation
on `(0, 1]`, separates the degree-33 optimizer from the closure of all four-write
outputs both in `Fin 17 → ℝ` and in the uniform norm on `[0, 1]`.
-/

namespace Paper46Closure

open Polynomial Paper46Rows Paper46Factor Paper46Composition

noncomputable section

/-- Degree-5 homogeneous obstruction polynomial in `(a, b, c, d, e, f) = (g₁₆, …, g₁₁)`. -/
def obstructionPoly (a b c d e f : ℝ) : ℝ :=
  2048 * a ^ 4 * f - 1536 * a ^ 3 * (b * e + c * d) +
    1344 * a ^ 2 * (b ^ 2 * d + b * c ^ 2) - 1232 * a * b ^ 3 * c + 231 * b ^ 5

/-- Evaluation of the obstruction polynomial on the top six coefficients of `g`. -/
def obstruction (g : ℝ[X]) : ℝ :=
  obstructionPoly (g.coeff 16) (g.coeff 15) (g.coeff 14) (g.coeff 13) (g.coeff 12) (g.coeff 11)

/-- Explicit polynomial expression for the degree-3 quartic-square defect of a monic octic `Q`. -/
def quarticDefect (Q : ℝ[X]) : ℝ :=
  Q.coeff 3 - Q.coeff 7 * Q.coeff 4 / 2 - Q.coeff 6 * Q.coeff 5 / 2 +
    3 * Q.coeff 7 ^ 2 * Q.coeff 5 / 8 + 3 * Q.coeff 7 * Q.coeff 6 ^ 2 / 8 -
    5 * Q.coeff 7 ^ 3 * Q.coeff 6 / 16 + 7 * Q.coeff 7 ^ 5 / 128

/-- `obstructionPoly` is homogeneous of degree 5. -/
theorem obstructionPoly_mul (s a b c d e f : ℝ) :
    obstructionPoly (s * a) (s * b) (s * c) (s * d) (s * e) (s * f) =
      s ^ 5 * obstructionPoly a b c d e f := by
  unfold obstructionPoly
  ring

/-- `obstructionPoly` vanishes whenever the top two coefficients `g₁₆` and `g₁₅` vanish. -/
theorem obstructionPoly_zero_top (c d e f : ℝ) :
    obstructionPoly 0 0 c d e f = 0 := by
  unfold obstructionPoly
  ring

/-- Generic algebraic identity relating `obstructionPoly` on the top six coefficients
of a monic octic square to `4096` times the degree-3 quartic-square defect. -/
theorem obstructionPoly_octic_sq (q7 q6 q5 q4 q3 : ℝ) :
    obstructionPoly
      1
      (2 * q7)
      (2 * q6 + q7 ^ 2)
      (2 * q5 + 2 * q7 * q6)
      (2 * q4 + 2 * q7 * q5 + q6 ^ 2)
      (2 * q3 + 2 * q7 * q4 + 2 * q6 * q5) =
    4096 * (q3 - q7 * q4 / 2 - q6 * q5 / 2 +
      3 * q7 ^ 2 * q5 / 8 + 3 * q7 * q6 ^ 2 / 8 -
      5 * q7 ^ 3 * q6 / 16 + 7 * q7 ^ 5 / 128) := by
  unfold obstructionPoly
  ring

/-- Generic algebraic vanishing of the degree-3 defect on a monic quartic square. -/
theorem quartic_sq_defect_zero (b3 b2 b1 b0 : ℝ) :
    (2 * b3 * b0 + 2 * b2 * b1) -
      (2 * b3) * (2 * b0 + 2 * b3 * b1 + b2 ^ 2) / 2 -
      (2 * b2 + b3 ^ 2) * (2 * b1 + 2 * b3 * b2) / 2 +
      3 * (2 * b3) ^ 2 * (2 * b1 + 2 * b3 * b2) / 8 +
      3 * (2 * b3) * (2 * b2 + b3 ^ 2) ^ 2 / 8 -
      5 * (2 * b3) ^ 3 * (2 * b2 + b3 ^ 2) / 16 +
      7 * (2 * b3) ^ 5 / 128 = 0 := by
  ring

private theorem sum_range_split (f : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ Finset.range (a + b), f i =
      (∑ i ∈ Finset.range a, f i) + ∑ j ∈ Finset.range b, f (a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

/-- Short convolution formula for the top coefficients `m ≤ n ≤ 2 * m` of `p ^ 2`
when `p.natDegree ≤ m`. -/
private theorem sq_coeff_top {p : ℝ[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hmn : m ≤ n) (hn : n ≤ 2 * m) :
    (p ^ 2).coeff n =
      ∑ j ∈ Finset.range (2 * m - n + 1), p.coeff (n - m + j) * p.coeff (m - j) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : n.succ = (m + 1) + (n - m) := by omega
  have h2 : m + 1 = (n - m) + (2 * m - n + 1) := by omega
  rw [h1, sum_range_split _ (m + 1) (n - m)]
  have hz1 :
      ∑ j ∈ Finset.range (n - m), p.coeff (m + 1 + j) * p.coeff (n - (m + 1 + j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hc : p.coeff (m + 1 + j) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hc, zero_mul]
  rw [hz1, add_zero, h2, sum_range_split _ (n - m) (2 * m - n + 1)]
  have hz2 : ∑ i ∈ Finset.range (n - m), p.coeff i * p.coeff (n - i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi' : i < n - m := Finset.mem_range.mp hi
      have hc : p.coeff (n - i) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hc, mul_zero]
  rw [hz2, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 2 * m - n + 1 := Finset.mem_range.mp hj
  have hsub : n - (n - m + j) = m - j := by omega
  rw [hsub]

private theorem monic_coeff_top {p : ℝ[X]} {n : ℕ} (hp : p.Monic) (hd : p.natDegree = n) :
    p.coeff n = 1 := by
  rw [← hd]
  exact hp.coeff_natDegree

private theorem coeff_C_mul_add_of_lt {p r : ℝ[X]} {k : ℕ} (a : ℝ) (hr : r.natDegree < k) :
    (C a * p + r).coeff k = a * p.coeff k := by
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hr, add_zero, coeff_C_mul]

private theorem affine_deg {u v p : ℝ[X]} {n : ℕ} (h : Affine u v p)
    (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) : p.natDegree ≤ n := by
  obtain ⟨a, b, c, rfl⟩ := h
  refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hu) ?_
  refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hv) ?_
  rw [natDegree_C]
  exact Nat.zero_le _

private theorem sq_coeff_16 {s : ℝ[X]} (hs : s.natDegree ≤ 8) :
    (s ^ 2).coeff 16 = s.coeff 8 * s.coeff 8 := by
  rw [sq_coeff_top hs (by decide) (by decide)]
  norm_num [Finset.sum_range_succ]

private theorem sq_coeff_15 {s : ℝ[X]} (hs : s.natDegree ≤ 8) :
    (s ^ 2).coeff 15 = 2 * s.coeff 8 * s.coeff 7 := by
  rw [sq_coeff_top hs (by decide) (by decide)]
  norm_num [Finset.sum_range_succ]
  ring

/-- On `C a * Q ^ 2` with `Q` monic of degree 8, `obstruction` equals
`4096 * a ^ 5 * quarticDefect Q`. -/
theorem obstruction_monic_square_poly {Q : ℝ[X]} (hQ : Q.Monic) (hQd : Q.natDegree = 8) (a : ℝ) :
    obstruction (C a * Q ^ 2) = 4096 * a ^ 5 * quarticDefect Q := by
  have hle : Q.natDegree ≤ 8 := hQd.le
  have h8 : Q.coeff 8 = 1 := monic_coeff_top hQ hQd
  have hc16 : (Q ^ 2).coeff 16 = 1 := by
    rw [sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h8]
  have hc15 : (Q ^ 2).coeff 15 = 2 * Q.coeff 7 := by
    rw [sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h8]
    ring
  have hc14 : (Q ^ 2).coeff 14 = 2 * Q.coeff 6 + Q.coeff 7 ^ 2 := by
    rw [sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h8]
    ring
  have hc13 : (Q ^ 2).coeff 13 = 2 * Q.coeff 5 + 2 * Q.coeff 7 * Q.coeff 6 := by
    rw [sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h8]
    ring
  have hc12 : (Q ^ 2).coeff 12 = 2 * Q.coeff 4 + 2 * Q.coeff 7 * Q.coeff 5 + Q.coeff 6 ^ 2 := by
    rw [sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h8]
    ring
  have hc11 :
      (Q ^ 2).coeff 11 = 2 * Q.coeff 3 + 2 * Q.coeff 7 * Q.coeff 4 + 2 * Q.coeff 6 * Q.coeff 5 := by
    rw [sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h8]
    ring
  simp only [obstruction, coeff_C_mul]
  rw [hc16, hc15, hc14, hc13, hc12, hc11, obstructionPoly_mul, obstructionPoly_octic_sq,
    quarticDefect]
  ring

/-- The explicit quartic-square defect vanishes on `B ^ 2 + R` for monic quartic `B`
and quadratic remainder `R`. -/
theorem quarticDefect_vanishes {Q B R : ℝ[X]} (hB : B.Monic) (hBd : B.natDegree = 4)
    (hR : R.natDegree ≤ 2) (he : Q = B ^ 2 + R) : quarticDefect Q = 0 := by
  have hle : B.natDegree ≤ 4 := hBd.le
  have h4 : B.coeff 4 = 1 := monic_coeff_top hB hBd
  have hq (k : ℕ) (hk : 2 < k) : Q.coeff k = (B ^ 2).coeff k := by
    rw [he, coeff_add, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR hk), add_zero]
  have hq7 : Q.coeff 7 = 2 * B.coeff 3 := by
    rw [hq 7 (by decide), sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h4]
    ring
  have hq6 : Q.coeff 6 = 2 * B.coeff 2 + B.coeff 3 ^ 2 := by
    rw [hq 6 (by decide), sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h4]
    ring
  have hq5 : Q.coeff 5 = 2 * B.coeff 1 + 2 * B.coeff 3 * B.coeff 2 := by
    rw [hq 5 (by decide), sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h4]
    ring
  have hq4 : Q.coeff 4 = 2 * B.coeff 0 + 2 * B.coeff 3 * B.coeff 1 + B.coeff 2 ^ 2 := by
    rw [hq 4 (by decide), sq_coeff_top hle (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, h4]
    ring
  have hq3 : Q.coeff 3 = 2 * B.coeff 3 * B.coeff 0 + 2 * B.coeff 2 * B.coeff 1 := by
    rw [hq 3 (by decide), pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ]
    ring
  rw [quarticDefect, hq7, hq6, hq5, hq4, hq3]
  exact quartic_sq_defect_zero (B.coeff 3) (B.coeff 2) (B.coeff 1) (B.coeff 0)

/-- Adding a polynomial of degree at most 10 does not change `obstruction`. -/
theorem obstruction_add_low_degree {p r : ℝ[X]} (hr : r.natDegree ≤ 10) :
    obstruction (p + r) = obstruction p := by
  have hc (k : ℕ) (hk : 10 < k) : (p + r).coeff k = p.coeff k := by
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk), add_zero]
  rw [obstruction, obstruction, hc 16 (by decide), hc 15 (by decide), hc 14 (by decide),
    hc 13 (by decide), hc 12 (by decide), hc 11 (by decide)]

/-- Every four-write output has degree at most 16. -/
theorem four_writes_natDegree_le {g : ℝ[X]} (hw : FourWrites ExtendedWrite g) :
    g.natDegree ≤ 16 := by
  obtain ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, h₁, h₂, h₃, h₄⟩ := hw
  obtain ⟨hp₁, hw₁⟩ := degrees_after_write h₁ natDegree_X_le hv
  obtain ⟨hp₂, hw₂⟩ := degrees_after_write h₂ hp₁ (hw₁.trans (by decide))
  obtain ⟨hp₃, hw₃⟩ := degrees_after_write h₃ hp₂ (hw₂.trans (by decide))
  obtain ⟨hg, _⟩ := degrees_after_write h₄ hp₃ (hw₃.trans (by decide))
  exact hg

/-- The obstruction polynomial `H` vanishes on EVERY four-write output, with no degree
or normal-form assumption. -/
theorem obstruction_vanishes_four_writes {g : ℝ[X]} (hw : FourWrites ExtendedWrite g) :
    obstruction g = 0 := by
  obtain ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, h₁, h₂, h₃, h₄⟩ := hw
  obtain ⟨hp₁, hw₁⟩ := degrees_after_write h₁ natDegree_X_le hv
  obtain ⟨hp₂, hw₂⟩ := degrees_after_write h₂ hp₁ (hw₁.trans (by decide))
  obtain ⟨hp₃, hw₃⟩ := degrees_after_write h₃ hp₂ (hw₂.trans (by decide))
  obtain ⟨hg_deg, _⟩ := degrees_after_write h₄ hp₃ (hw₃.trans (by decide))
  by_cases hg16 : g.coeff 16 = 0
  · obtain ⟨α, s, t, hs, ht, hgeq⟩ := h₄.1
    have hs_deg : s.natDegree ≤ 8 := affine_deg hs hp₃ (hw₃.trans (by decide))
    have ht_deg : t.natDegree ≤ 8 := affine_deg ht hp₃ (hw₃.trans (by decide))
    have h16 : g.coeff 16 = α * (s.coeff 8 * s.coeff 8) := by
      rw [hgeq, coeff_C_mul_add_of_lt α (by omega : t.natDegree < 16), sq_coeff_16 hs_deg]
    have h15 : g.coeff 15 = α * (2 * s.coeff 8 * s.coeff 7) := by
      rw [hgeq, coeff_C_mul_add_of_lt α (by omega : t.natDegree < 15), sq_coeff_15 hs_deg]
    have hg15 : g.coeff 15 = 0 := by
      rw [h15]
      rcases mul_eq_zero.mp (h16.symm.trans hg16) with hα | hs8
      · simp [hα]
      · rcases mul_eq_zero.mp hs8 with hs8' | hs8' <;> simp [hs8']
    rw [obstruction, hg16, hg15]
    exact obstructionPoly_zero_top _ _ _ _
  · have hd : g.natDegree = 2 * 8 := le_antisymm hg_deg (le_natDegree_of_ne_zero hg16)
    obtain ⟨a, f, r, haff, hf, hfd, hr, hgeq⟩ :=
      normal_form (n := 8) (d := 4) hp₃ hw₃ (by decide) h₄.1 hd
    obtain ⟨b, B, R, _, hB, hBd, hR, hfeq⟩ :=
      normal_form (n := 4) (d := 2) hp₂ hw₂ (by decide) (absorb_affine h₃ haff) hfd
    have hb : b = 1 := by
      have hB8 : (B ^ 2).coeff 8 = 1 :=
        monic_coeff_top (hB.pow 2) (by rw [natDegree_pow, hBd])
      calc
        b = b * (B ^ 2).coeff 8 := by rw [hB8, mul_one]
        _ = (C b * B ^ 2 + R).coeff 8 :=
          (coeff_C_mul_add_of_lt b (by omega : R.natDegree < 8)).symm
        _ = f.coeff 8 := by rw [hfeq]
        _ = 1 := monic_coeff_top hf hfd
    rw [hb, C_1, one_mul] at hfeq
    rw [hgeq, obstruction_add_low_degree (hr.trans (by decide)),
      obstruction_monic_square_poly hf hfd a, quarticDefect_vanishes hB hBd hR hfeq, mul_zero]

/-- The obstruction polynomial `H` vanishes on every non-aliasing four-write output. -/
theorem obstruction_vanishes_polar {g : ℝ[X]} (hw : FourWrites PolarWrite g) :
    obstruction g = 0 :=
  obstruction_vanishes_four_writes (extended_four_of_polar hw)

/-- Equality between `Paper46Factor.delta3` and the explicit degree-3 defect `quarticDefect`. -/
theorem delta3_eq_quarticDefect (Q : ℝ[X]) : delta3 Q = quarticDefect Q := by
  simp only [delta3, quarticDefect]
  ring

/-- At `g = C a * Q ^ 2` with `Q` monic of degree 8, `H(g) = 4096 * a ^ 5 * Δ₃(Q)`. -/
theorem obstruction_monic_square {Q : ℝ[X]} (hQ : Q.Monic) (hQd : Q.natDegree = 8) (a : ℝ) :
    obstruction (C a * Q ^ 2) = 4096 * a ^ 5 * delta3 Q := by
  rw [obstruction_monic_square_poly hQ hQd a, delta3_eq_quarticDefect]

/-- Degree-`≤ 16` coefficient vector of a polynomial. -/
def coeffVec (g : ℝ[X]) : Fin 17 → ℝ := fun i => g.coeff i.val

/-- Evaluation of `obstructionPoly` on a coefficient vector `v : Fin 17 → ℝ`. -/
def obstructionVec (v : Fin 17 → ℝ) : ℝ :=
  obstructionPoly (v 16) (v 15) (v 14) (v 13) (v 12) (v 11)

/-- Coefficient-space image of four-write outputs in `Fin 17 → ℝ`. -/
def FourWriteCoeffs (write : ℝ[X] → ℝ[X] → ℝ[X] → ℝ[X] → Prop) : Set (Fin 17 → ℝ) :=
  {v | ∃ g : ℝ[X], FourWrites write g ∧ coeffVec g = v}

theorem obstructionVec_coeffVec (g : ℝ[X]) :
    obstructionVec (coeffVec g) = obstruction g := rfl

/-- `obstructionVec` is continuous on `Fin 17 → ℝ`. -/
theorem continuous_obstructionVec : Continuous obstructionVec := by
  unfold obstructionVec obstructionPoly
  have ha : Continuous (fun v : Fin 17 → ℝ => v 16) := continuous_apply 16
  have hb : Continuous (fun v : Fin 17 → ℝ => v 15) := continuous_apply 15
  have hc : Continuous (fun v : Fin 17 → ℝ => v 14) := continuous_apply 14
  have hd : Continuous (fun v : Fin 17 → ℝ => v 13) := continuous_apply 13
  have he : Continuous (fun v : Fin 17 → ℝ => v 12) := continuous_apply 12
  have hf : Continuous (fun v : Fin 17 → ℝ => v 11) := continuous_apply 11
  have h1 : Continuous (fun v : Fin 17 → ℝ => 2048 * v 16 ^ 4 * v 11) :=
    (continuous_const.mul (ha.pow 4)).mul hf
  have h2 : Continuous (fun v : Fin 17 → ℝ => 1536 * v 16 ^ 3 * (v 15 * v 12 + v 14 * v 13)) :=
    (continuous_const.mul (ha.pow 3)).mul ((hb.mul he).add (hc.mul hd))
  have h3 : Continuous (fun v : Fin 17 → ℝ =>
      1344 * v 16 ^ 2 * (v 15 ^ 2 * v 13 + v 15 * v 14 ^ 2)) :=
    (continuous_const.mul (ha.pow 2)).mul (((hb.pow 2).mul hd).add (hb.mul (hc.pow 2)))
  have h4 : Continuous (fun v : Fin 17 → ℝ => 1232 * v 16 * v 15 ^ 3 * v 14) :=
    ((continuous_const.mul ha).mul (hb.pow 3)).mul hc
  have h5 : Continuous (fun v : Fin 17 → ℝ => 231 * v 15 ^ 5) :=
    continuous_const.mul (hb.pow 5)
  exact (((h1.sub h2).add h3).sub h4).add h5

/-- By continuity, `obstructionVec` vanishes on the closure of all four-write
coefficient vectors in `Fin 17 → ℝ`. -/
theorem obstructionVec_vanishes_on_closure {v : Fin 17 → ℝ}
    (hv : v ∈ closure (FourWriteCoeffs ExtendedWrite)) :
    obstructionVec v = 0 := by
  have hclosed : IsClosed {w : Fin 17 → ℝ | obstructionVec w = 0} :=
    isClosed_eq continuous_obstructionVec continuous_const
  have hsub : FourWriteCoeffs ExtendedWrite ⊆ {w : Fin 17 → ℝ | obstructionVec w = 0} := by
    rintro w ⟨g, hg, rfl⟩
    exact obstruction_vanishes_four_writes hg
  exact closure_minimal hsub hclosed hv

private def node (j : Fin 17) : ℝ := ((j.val : ℝ) + 1) / 17

private def nodeSq (j : Fin 17) : ℝ := node j ^ 2

private theorem node_pos (j : Fin 17) : 0 < node j := by
  unfold node
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j.val) zero_lt_one) (by norm_num)

private theorem node_mem_Icc (j : Fin 17) : node j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(node_pos j).le, ?_⟩
  unfold node
  rw [div_le_one (by norm_num : (0 : ℝ) < 17)]
  have hj : ((j.val + 1 : ℕ) : ℝ) ≤ ((17 : ℕ) : ℝ) := Nat.cast_le.mpr j.isLt
  simpa using hj

private theorem nodeSq_injective : Function.Injective nodeSq := by
  intro i j hij
  have hprod : (node i - node j) * (node i + node j) = 0 := by
    have hsq : node i ^ 2 = node j ^ 2 := hij
    calc
      (node i - node j) * (node i + node j) = node i ^ 2 - node j ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hpos : 0 < node i + node j := add_pos (node_pos i) (node_pos j)
  have hnode : node i = node j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  have hcast : (i.val : ℝ) = (j.val : ℝ) := by
    have hmul : node i * 17 = node j * 17 := congrArg (· * 17) hnode
    unfold node at hmul
    have h17 : (17 : ℝ) ≠ 0 := by norm_num
    rw [div_mul_cancel₀ _ h17, div_mul_cancel₀ _ h17] at hmul
    exact add_right_cancel hmul
  exact Fin.ext (Nat.cast_injective hcast)

private def lagrangeBasis (j : Fin 17) : ℝ[X] :=
  ∏ m ∈ Finset.univ.erase j, (C ((nodeSq j - nodeSq m)⁻¹) * (X - C (nodeSq m)))

private theorem eval_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, eval_add, ih]

private theorem eval_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.prod_cons, eval_mul, ih]

private theorem coeff_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, coeff_add, ih]

private theorem natDegree_mul_le' (p q : ℝ[X]) :
    (p * q).natDegree ≤ p.natDegree + q.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [natDegree_mul hp hq]

private theorem natDegree_prod_le_card {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    have h1 : (f a).natDegree ≤ 1 := hf a (Finset.mem_cons.mpr (Or.inl rfl))
    have h2 : (∏ i ∈ s, f i).natDegree ≤ s.card :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have hmul := natDegree_mul_le' (f a) (∏ i ∈ s, f i)
    omega

private theorem natDegree_sum_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {n : ℕ}
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (∑ i ∈ s, f i).natDegree ≤ n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact natDegree_add_le_of_degree_le
      (hf a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem lagrangeBasis_natDegree (j : Fin 17) : (lagrangeBasis j).natDegree ≤ 16 := by
  unfold lagrangeBasis
  have hcard : (Finset.univ.erase j).card = 16 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine natDegree_prod_le_card _ _ fun m _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_sub_le _ _).trans
    (max_le natDegree_X_le (by rw [natDegree_C]; exact Nat.zero_le _))

private theorem lagrangeBasis_eval_self (j : Fin 17) :
    (lagrangeBasis j).eval (nodeSq j) = 1 := by
  unfold lagrangeBasis
  rw [eval_prod']
  refine Finset.prod_eq_one fun m hm => ?_
  have hne : nodeSq j - nodeSq m ≠ 0 :=
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hm).1 (nodeSq_injective h.symm)
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_cancel₀ hne]

private theorem lagrangeBasis_eval_ne {j k : Fin 17} (hjk : k ≠ j) :
    (lagrangeBasis j).eval (nodeSq k) = 0 := by
  unfold lagrangeBasis
  rw [eval_prod']
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩) ?_
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, sub_self, mul_zero]

private theorem eq_zero_of_eval_eq_zero_fin :
    ∀ {n : ℕ} {f : Fin n → ℝ}, Function.Injective f →
      ∀ {q : ℝ[X]}, q.natDegree < n → (∀ i : Fin n, q.eval (f i) = 0) → q = 0
  | 0, _, _, _, hdeg, _ => by omega
  | n + 1, f, hfinj, q, hdeg, hq => by
    by_contra hq0
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (hq 0)
    have hX1 : (X - C (f 0)).coeff 1 = 1 := by simp
    have hXne : X - C (f 0) ≠ 0 := by
      intro h
      have h0 : (X - C (f 0)).coeff 1 = 0 := by rw [h, coeff_zero]
      rw [hX1] at h0
      norm_num at h0
    have hrne : r ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hr
      exact hq0 hr
    have hXdeg : (X - C (f 0)).natDegree = 1 := by
      apply le_antisymm
      · exact (natDegree_sub_le _ _).trans
          (max_le natDegree_X_le (by rw [natDegree_C]; exact Nat.zero_le _))
      · exact le_natDegree_of_ne_zero (by rw [hX1]; exact one_ne_zero)
    have hrdeg : r.natDegree < n := by
      have hmul := congrArg natDegree hr
      rw [natDegree_mul hXne hrne, hXdeg] at hmul
      omega
    have hreq : ∀ i : Fin n, r.eval (f i.succ) = 0 := by
      intro i
      have hev := hq i.succ
      rw [hr, eval_mul, eval_sub, eval_X, eval_C] at hev
      have hne : f i.succ - f 0 ≠ 0 :=
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero i (hfinj h)
      exact (mul_eq_zero.mp hev).resolve_left hne
    exact hrne (eq_zero_of_eval_eq_zero_fin (hfinj.comp (Fin.succ_injective n)) hrdeg hreq)

private theorem coeff_eq_sum_oddPoly_eval {p : ℝ[X]} (hp : p.natDegree ≤ 16) (k : ℕ) :
    p.coeff k =
      ∑ j : Fin 17, ((node j)⁻¹ * (lagrangeBasis j).coeff k) * (oddPoly p).eval (node j) := by
  let interp : ℝ[X] := ∑ j : Fin 17, C (p.eval (nodeSq j)) * lagrangeBasis j
  have hinterp_deg : interp.natDegree ≤ 16 :=
    natDegree_sum_le' _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree j)
  have hdiff_deg : (p - interp).natDegree < 17 := by
    have hle : (p - interp).natDegree ≤ 16 :=
      (natDegree_sub_le _ _).trans (max_le hp hinterp_deg)
    omega
  have hdiff_eval : ∀ m : Fin 17, (p - interp).eval (nodeSq m) = 0 := by
    intro m
    rw [eval_sub]
    have hi : interp.eval (nodeSq m) = p.eval (nodeSq m) := by
      dsimp only [interp]
      rw [eval_sum', Finset.sum_eq_single m]
      · rw [eval_mul, eval_C, lagrangeBasis_eval_self, mul_one]
      · intro j _ hjm
        rw [eval_mul, eval_C, lagrangeBasis_eval_ne (Ne.symm hjm), mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hi, sub_self]
  have hp_eq : p = interp :=
    sub_eq_zero.mp (eq_zero_of_eval_eq_zero_fin nodeSq_injective hdiff_deg hdiff_eval)
  have hcoeff : p.coeff k = ∑ j : Fin 17, p.eval (nodeSq j) * (lagrangeBasis j).coeff k := by
    refine (congrArg (fun z : ℝ[X] => z.coeff k) hp_eq).trans ?_
    dsimp only [interp]
    rw [coeff_sum']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul]
  rw [hcoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hodd : (oddPoly p).eval (node j) = node j * p.eval (nodeSq j) := by
    unfold oddPoly nodeSq
    rw [eval_mul, eval_X, eval_comp, eval_pow, eval_X]
  rw [hodd]
  have hne : node j ≠ 0 := (node_pos j).ne'
  calc
    p.eval (nodeSq j) * (lagrangeBasis j).coeff k
      = ((node j)⁻¹ * node j) * p.eval (nodeSq j) * (lagrangeBasis j).coeff k := by
          rw [inv_mul_cancel₀ hne, one_mul]
    _ = ((node j)⁻¹ * (lagrangeBasis j).coeff k) * (node j * p.eval (nodeSq j)) := by ring

private theorem abs_add_le' (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    exact add_le_add (neg_abs_le x) (neg_abs_le y)
  · exact add_le_add (le_abs_self x) (le_abs_self y)

private theorem abs_sum_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (abs_add_le' _ _).trans (add_le_add (le_refl _) ih)

private theorem sum_nonneg' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact add_nonneg (hf a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem sum_le_sum' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hfg : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact add_le_add (hfg a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih fun i hi => hfg i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem single_le_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp at ha
  | cons b s _ ih =>
    rw [Finset.sum_cons]
    rcases Finset.mem_cons.mp ha with rfl | has
    · have hrest : 0 ≤ ∑ i ∈ s, f i :=
        sum_nonneg' s f fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
      have := add_le_add (le_refl (f a)) hrest
      simpa using this
    · have hb0 : 0 ≤ f b := hf b (Finset.mem_cons.mpr (Or.inl rfl))
      have hih : f a ≤ ∑ i ∈ s, f i :=
        ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))) has
      have := add_le_add hb0 hih
      simpa using this

/-- Any degree-`≤ 16` polynomial with `0 < obstruction h` is bounded away from all
four-write outputs in the uniform norm on `[0, 1]`. -/
theorem uniform_separation_of_obstruction_pos {h : ℝ[X]}
    (hh_deg : h.natDegree ≤ 16) (hpos : 0 < obstruction h) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ g : ℝ[X], FourWrites ExtendedWrite g →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |(oddPoly g).eval x - (oddPoly h).eval x| := by
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp continuous_obstructionVec (coeffVec h) (obstruction h) hpos
  let w : Fin 17 → Fin 17 → ℝ := fun k j => (node j)⁻¹ * (lagrangeBasis j).coeff k.val
  let M : ℝ := (∑ k : Fin 17, ∑ j : Fin 17, |w k j|) + 1
  have hM_pos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ k : Fin 17, ∑ j : Fin 17, |w k j| :=
      sum_nonneg' _ _ fun k _ => sum_nonneg' _ _ fun j _ => abs_nonneg _
    exact add_pos_of_nonneg_of_pos hsum_nonneg zero_lt_one
  refine ⟨δ / M, div_pos hδ hM_pos, fun g hg => ?_⟩
  by_contra hno
  have hall : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(oddPoly g).eval x - (oddPoly h).eval x| < δ / M := by
    intro x hx
    by_contra hge
    exact hno ⟨x, hx, not_lt.mp hge⟩
  have hg_deg : g.natDegree ≤ 16 := four_writes_natDegree_le hg
  have hdist : dist (coeffVec g) (coeffVec h) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro k
    rw [Real.dist_eq]
    have hsub : coeffVec g k - coeffVec h k =
        ∑ j : Fin 17, w k j * ((oddPoly g).eval (node j) - (oddPoly h).eval (node j)) := by
      unfold coeffVec
      rw [coeff_eq_sum_oddPoly_eval hg_deg k.val, coeff_eq_sum_oddPoly_eval hh_deg k.val,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      ring
    have hle1 : |coeffVec g k - coeffVec h k| ≤
        ∑ j : Fin 17, |w k j| * |(oddPoly g).eval (node j) - (oddPoly h).eval (node j)| := by
      rw [hsub]
      refine (abs_sum_le' _ _).trans ?_
      refine sum_le_sum' _ _ _ fun j _ => ?_
      exact (abs_mul _ _).le
    have hle2 :
        ∑ j : Fin 17, |w k j| * |(oddPoly g).eval (node j) - (oddPoly h).eval (node j)| ≤
        (∑ j : Fin 17, |w k j|) * (δ / M) := by
      rw [Finset.sum_mul]
      refine sum_le_sum' _ _ _ fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hall (node j) (node_mem_Icc j)).le (abs_nonneg _)
    have hrow_lt : ∑ j : Fin 17, |w k j| < M := by
      have hsingle : ∑ j : Fin 17, |w k j| ≤ ∑ k' : Fin 17, ∑ j : Fin 17, |w k' j| :=
        single_le_sum' _ (fun k' => ∑ j : Fin 17, |w k' j|)
          (fun k' _ => sum_nonneg' _ _ fun j _ => abs_nonneg _)
          (Finset.mem_univ k)
      exact lt_of_le_of_lt hsingle (lt_add_one _)
    have hlt3 : (∑ j : Fin 17, |w k j|) * (δ / M) < δ := by
      have hmul := mul_lt_mul_of_pos_right hrow_lt (div_pos hδ hM_pos)
      have hMδ : M * (δ / M) = δ := by
        rw [mul_comm, div_mul_cancel₀ δ hM_pos.ne']
      rw [hMδ] at hmul
      exact hmul
    exact lt_of_le_of_lt (hle1.trans hle2) hlt3
  have hlt := hcont (coeffVec g) hdist
  have hv0 : obstructionVec (coeffVec g) = 0 := obstruction_vanishes_four_writes hg
  rw [Real.dist_eq, hv0, obstructionVec_coeffVec, zero_sub, abs_neg, abs_of_pos hpos] at hlt
  exact lt_irrefl _ hlt

/-- The degree-33 maximizer satisfies `H(h) = 4096 * c ^ 5 * Δ₃(Q) > 0`, lies outside
the coefficient-space closure of both four-write families, and is uniformly bounded away
on `[0, 1]` from every realizable four-write polynomial. -/
theorem degree33_closure_exclusion :
    ∃ (z : Fin 33 → ℝ) (h : ℝ[X]) (c : ℝ),
      z ∈ Metric.closedBall (Paper46Bridge.center Paper46Scalar.D Paper46Scalar.scaledCenter)
        (1 / (2 : ℝ) ^ 100) ∧
      (∀ r : Paper46System.RowIdx, Paper46System.evalFReal (Paper46Bridge.unpack z) r = 0) ∧
      (∀ x, (oddPoly h).eval x = Paper46Rows.value z x) ∧
      admissible h ∧ h.natDegree = 16 ∧
      0 < c ∧ h = C c * (octic z) ^ 2 ∧ 0 < delta3 (octic z) ∧
      obstruction h = 4096 * c ^ 5 * delta3 (octic z) ∧
      0 < obstruction h ∧
      coeffVec h ∉ closure (FourWriteCoeffs ExtendedWrite) ∧
      coeffVec h ∉ closure (FourWriteCoeffs PolarWrite) ∧
      (∃ ε : ℝ, 0 < ε ∧
        ∀ p : ℝ[X], Realizable ExtendedWrite p →
          ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |p.eval x - (oddPoly h).eval x|) ∧
      (∃ ε : ℝ, 0 < ε ∧
        ∀ p : ℝ[X], Realizable PolarWrite p →
          ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |p.eval x - (oddPoly h).eval x|) := by
  obtain ⟨z, h, c, hz, hF, he, ha, hd, hc, hf, hQ, hQd, hΔ, _⟩ :=
    optimality_with_obstruction
  have hH_eq : obstruction h = 4096 * c ^ 5 * delta3 (octic z) := by
    rw [hf]
    exact obstruction_monic_square hQ hQd c
  have hH_pos : 0 < obstruction h := by
    rw [hH_eq]
    exact mul_pos (mul_pos (by norm_num) (pow_pos hc 5)) hΔ
  have hnot_ext : coeffVec h ∉ closure (FourWriteCoeffs ExtendedWrite) := by
    intro hmem
    have hzero := obstructionVec_vanishes_on_closure (v := coeffVec h) hmem
    rw [obstructionVec_coeffVec] at hzero
    exact hH_pos.ne' hzero
  have hnot_pol : coeffVec h ∉ closure (FourWriteCoeffs PolarWrite) := by
    intro hmem
    have hsub : FourWriteCoeffs PolarWrite ⊆ FourWriteCoeffs ExtendedWrite := by
      rintro v ⟨g, hg, rfl⟩
      exact ⟨g, extended_four_of_polar hg, rfl⟩
    exact hnot_ext (closure_mono hsub hmem)
  obtain ⟨ε, hε, hsep⟩ := uniform_separation_of_obstruction_pos hd.le hH_pos
  have hsep_ext :
      ∀ p : ℝ[X], Realizable ExtendedWrite p →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |p.eval x - (oddPoly h).eval x| := by
    rintro p ⟨g, hg, hagree⟩
    obtain ⟨x, hx, hgap⟩ := hsep g hg
    rw [hagree x hx] at hgap
    exact ⟨x, hx, hgap⟩
  have hsep_pol :
      ∀ p : ℝ[X], Realizable PolarWrite p →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |p.eval x - (oddPoly h).eval x| := by
    rintro p ⟨g, hg, hagree⟩
    exact hsep_ext p ⟨g, extended_four_of_polar hg, hagree⟩
  exact ⟨z, h, c, hz, hF, he, ha, hd, hc, hf, hΔ, hH_eq, hH_pos,
    hnot_ext, hnot_pol, ⟨ε, hε, hsep_ext⟩, ⟨ε, hε, hsep_pol⟩⟩

end
end Paper46Closure

end

end Papers.other_five_squarings
