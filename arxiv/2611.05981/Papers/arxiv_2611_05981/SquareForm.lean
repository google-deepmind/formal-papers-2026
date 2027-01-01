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

public import Papers.arxiv_2611_05981.UpdateStability

/-!
# Homogeneous square-root test functions of Lemma 6.7
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

/-- Coefficients of two nonnegative linear forms on bit weights. -/
structure Form where
  /-- Coefficient at zero in the first form. -/
  a : ℝ
  /-- Coefficient at one in the first form. -/
  b : ℝ
  /-- Coefficient at zero in the second form. -/
  c : ℝ
  /-- Coefficient at one in the second form. -/
  d : ℝ
  /-- Nonnegativity at zero. -/
  ha : 0 ≤ a
  /-- Nonnegativity at one. -/
  hb : 0 ≤ b
  /-- Nonnegativity at zero for the second form. -/
  hc : 0 ≤ c
  /-- Nonnegativity at one for the second form. -/
  hd : 0 ≤ d

namespace Form

variable (R : Form) {x y u v t : ℝ}

/-- Geometric mean before subtracting the endpoint values. -/
@[expose] def geom (x y : ℝ) := √((R.a * x + R.b * y) * (R.c * x + R.d * y))

/-- Linear interpolant of the two endpoint values, in homogeneous coordinates. -/
@[expose] def line (x y : ℝ) := x * √(R.a * R.c) + y * √(R.b * R.d)

/-- Test in unnormalized coordinates. -/
@[expose] def value (x y : ℝ) := R.geom x y - R.line x y

/-- Test in probability coordinates. -/
@[expose] def test (p : ℝ) := R.value (1 - p) p

/-- The denominator obtained by rationalizing the square-root difference. -/
@[expose] def denom (p : ℝ) := R.geom (1 - p) p + R.line (1 - p) p

/-- Coefficient of the rationalized product. -/
@[expose] def delta := (√(R.a * R.d) - √(R.b * R.c)) ^ 2

theorem delta_nonneg : 0 ≤ R.delta := sq_nonneg _

theorem line_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ R.line x y :=
  add_nonneg (mul_nonneg hx (sqrt_nonneg _)) (mul_nonneg hy (sqrt_nonneg _))

theorem geom_sq (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R.geom x y ^ 2 = (R.a * x + R.b * y) * (R.c * x + R.d * y) :=
  sq_sqrt (mul_nonneg (add_nonneg (mul_nonneg R.ha hx) (mul_nonneg R.hb hy))
    (add_nonneg (mul_nonneg R.hc hx) (mul_nonneg R.hd hy)))

theorem identity (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R.geom x y ^ 2 - R.line x y ^ 2 = x * y * R.delta := by
  have he : √(R.a * R.c) * √(R.b * R.d) = √(R.a * R.d) * √(R.b * R.c) := by
    rw [← sqrt_mul (mul_nonneg R.ha R.hc), ← sqrt_mul (mul_nonneg R.ha R.hd)]
    congr 1
    ring
  rw [R.geom_sq hx hy, line, delta, add_sq, sub_sq, mul_pow, mul_pow,
    sq_sqrt (mul_nonneg R.ha R.hc), sq_sqrt (mul_nonneg R.hb R.hd),
    sq_sqrt (mul_nonneg R.ha R.hd), sq_sqrt (mul_nonneg R.hb R.hc)]
  linarith only [congrArg (fun z ↦ x * y * z) he]

theorem nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ R.value x y := by
  apply sub_nonneg.mpr
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  exact sub_nonneg.mp ((R.identity hx hy).symm ▸
    mul_nonneg (mul_nonneg hx hy) R.delta_nonneg)

theorem square_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R.value x y ^ 2 ≤ x * y * R.delta := by
  have ht := mul_nonneg (R.line_nonneg hx hy) (R.nonneg hx hy)
  unfold value at ht ⊢
  linarith only [ht, R.identity hx hy]

theorem rational {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    R.test p * R.denom p = (1 - p) * p * R.delta := by
  rw [test, value, denom, mul_comm, ← sq_sub_sq, R.identity (sub_nonneg.mpr hp.2) hp.1]

theorem test_pos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ R.test p :=
  R.nonneg (sub_nonneg.mpr hp.2) hp.1

theorem homogeneous (ht : 0 ≤ t) (x y : ℝ) : R.value (t * x) (t * y) = t * R.value x y := by
  have he : R.geom (t * x) (t * y) = t * R.geom x y := by
    unfold geom
    rw [show (R.a * (t * x) + R.b * (t * y)) * (R.c * (t * x) + R.d * (t * y)) =
      t ^ 2 * ((R.a * x + R.b * y) * (R.c * x + R.d * y)) by ring,
      sqrt_mul (sq_nonneg t), sqrt_sq ht]
  unfold value
  rw [he, line, line]
  ring

theorem zero_right (hx : 0 ≤ x) : R.value x 0 = 0 := by
  simpa [value, geom, line] using R.homogeneous hx 1 0

theorem zero_left (hy : 0 ≤ y) : R.value 0 y = 0 := by
  simpa [value, geom, line] using R.homogeneous hy 0 1

theorem at_zero : R.test 0 = 0 := by simpa [test] using R.zero_right zero_le_one

theorem at_one : R.test 1 = 0 := by simpa [test] using R.zero_left zero_le_one

end Form

end

end

end Papers.arxiv_2611_05981.Square
