module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SquareProduct

/-!
# Composition of the tests and variation across a chord
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

namespace Form

variable (R : Form) {x y u v s : ℝ}

/-- Reverse the roles of the two bits. -/
@[expose] def swap : Form := ⟨R.b, R.a, R.d, R.c, R.hb, R.ha, R.hd, R.hc⟩

theorem swap_value (x y : ℝ) : R.swap.value x y = R.value y x := by
  simp only [swap, value, geom, line, add_comm]

theorem swap_test (s : ℝ) : R.swap.test s = R.test (1 - s) := by
  rw [test, test, R.swap_value, sub_sub_cancel]

/-- Apply the two forms to the endpoints of a chosen segment in the nonnegative quadrant. -/
@[expose] def segment (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) : Form where
  a := R.a * x + R.b * y
  b := R.a * u + R.b * v
  c := R.c * x + R.d * y
  d := R.c * u + R.d * v
  ha := add_nonneg (mul_nonneg R.ha hx) (mul_nonneg R.hb hy)
  hb := add_nonneg (mul_nonneg R.ha hu) (mul_nonneg R.hb hv)
  hc := add_nonneg (mul_nonneg R.hc hx) (mul_nonneg R.hd hy)
  hd := add_nonneg (mul_nonneg R.hc hu) (mul_nonneg R.hd hv)

theorem segment_value (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    R.value (a * x + b * u) (a * y + b * v) =
      (R.segment hx hy hu hv).value a b + a * R.value x y + b * R.value u v := by
  have he : R.geom (a * x + b * u) (a * y + b * v) = (R.segment hx hy hu hv).geom a b := by
    unfold geom segment
    congr 2 <;> ring
  unfold value
  rw [he]
  simp only [line, segment, geom]
  ring

theorem mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : y ≤ v) :
    R.value x y ≤ R.value u v := by
  have ha := sub_nonneg.mpr hu
  have hb := sub_nonneg.mpr hv
  have he := R.segment_value hx hy ha hb 1 1
  simp only [one_mul, add_sub_cancel] at he
  linarith only [he, (R.segment hx hy ha hb).nonneg zero_le_one zero_le_one, R.nonneg ha hb]

theorem test_le (hs : s ∈ Set.Icc (0 : ℝ) 1) : R.test s ≤ R.value 1 1 :=
  R.mono (sub_nonneg.mpr hs.2) hs.1 (sub_le_self _ hs.1) hs.2

theorem test_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |R.test s| ≤ R.value 1 1 := by
  rw [abs_of_nonneg (R.test_pos hs)]
  exact R.test_le hs

/-- Difference between `test (s*t)` and its chord from 0 to `t`. -/
@[expose] def restrict (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
  R.segment zero_le_one le_rfl (sub_nonneg.mpr hs.2) hs.1

theorem restrict_eq (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (R.restrict hs).test t = R.test (s * t) - t * R.test s := by
  have he := R.segment_value zero_le_one le_rfl (sub_nonneg.mpr hs.2) hs.1 (1 - t) t
  rw [R.zero_right zero_le_one, show (1 - t) * 1 + t * (1 - s) = 1 - s * t by ring,
    mul_zero, zero_add, mul_comm t s] at he
  unfold restrict test
  linarith only [he]

end Form

end

end

end Papers.arxiv_2611_05981.Square
