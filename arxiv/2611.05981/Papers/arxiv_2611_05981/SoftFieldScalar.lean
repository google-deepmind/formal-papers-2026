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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar functions for the soft-field recursion

The two tilted exponential weights simplify pointwise. The potential
integrand is a bounded ratio, obtained by rationalizing the sum of the
two square roots.
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

/-- Marginal associated to a finite half-log-odds field. -/
@[expose] noncomputable def q (z : ℝ) : ℝ := Real.exp (2 * z) / (1 + Real.exp (2 * z))

/-- Factor in the intensity measure for the Poisson process. -/
@[expose] noncomputable def w (z : ℝ) : ℝ := Real.sqrt (1 + Real.exp (2 * z))

/-- Field increment from a single unfrozen child. -/
@[expose] noncomputable def a (z : ℝ) : ℝ := -(1 / 2) * Real.log (q z)

/-- Ratio of the potential function to the marginal weight. -/
@[expose] noncomputable def ratio (z : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (q z) + Real.sqrt (1 - q z))

/-- Uniform lower bound on the ratio, attained at zero field. -/
@[expose] noncomputable def c₀ : ℝ := 2 * (Real.sqrt 2 - 1)

theorem q_pos (z : ℝ) : 0 < q z := by
  unfold q
  positivity

theorem q_lt_one (z : ℝ) : q z < 1 := by
  unfold q
  rw [div_lt_one (by positivity)]
  linarith

theorem one_sub_q (z : ℝ) : 1 - q z = 1 / (1 + Real.exp (2 * z)) := by
  unfold q
  field_simp
  ring

theorem q_neg (z : ℝ) : q (-z) = 1 - q z := by
  rw [one_sub_q, q, mul_neg, Real.exp_neg]
  field_simp
  exact add_comm _ _

theorem w_pos (z : ℝ) : 0 < w z := by
  unfold w
  positivity

theorem w_nonneg (z : ℝ) : 0 ≤ w z := (w_pos z).le

theorem w_sq (z : ℝ) : w z ^ 2 = 1 + Real.exp z ^ 2 := by
  rw [w, Real.sq_sqrt (by positivity), two_mul, Real.exp_add, sq]

theorem sqrt_q (z : ℝ) : Real.sqrt (q z) = Real.exp z / w z := by
  rw [q, Real.sqrt_div (Real.exp_pos _).le, ← Real.exp_half, mul_div_cancel_left₀ _ two_ne_zero]
  rfl

theorem sqrt_one_sub_q (z : ℝ) : Real.sqrt (1 - q z) = 1 / w z := by
  rw [one_sub_q, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rfl

theorem a_nonneg (z : ℝ) : 0 ≤ a z :=
  mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos (q_pos z).le (q_lt_one z).le)

theorem exp_neg_a (z : ℝ) : Real.exp (-a z) = Real.sqrt (q z) := by
  rw [show -a z = Real.log (q z) / 2 by unfold a; ring, Real.exp_half, Real.exp_log (q_pos z)]

theorem plus_eq (z : ℝ) : w z * Real.exp (a z) = Real.exp z + Real.exp (-z) := by
  have hw := w_pos z
  rw [show Real.exp (a z) = (Real.exp (-a z))⁻¹ by rw [Real.exp_neg, inv_inv],
    exp_neg_a, sqrt_q, Real.exp_neg]
  field_simp
  linarith only [w_sq z]

theorem minus_eq (z : ℝ) : w z * Real.exp (-a z) = Real.exp z := by
  rw [exp_neg_a, sqrt_q, mul_div_cancel₀ _ (w_pos z).ne']

theorem w_le (z : ℝ) : w z ≤ Real.exp z + Real.exp (-z) := by
  rw [← plus_eq]
  exact le_mul_of_one_le_right (w_nonneg z) (Real.one_le_exp (a_nonneg z))

theorem plus_le (z : ℝ) : w z * Real.exp (a z) ≤ Real.exp z + Real.exp (-z) :=
  (plus_eq z).le

theorem minus_le (z : ℝ) : w z * Real.exp (-a z) ≤ Real.exp z + Real.exp (-z) := by
  rw [minus_eq]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem half_le : 1 / 2 ≤ c₀ := by
  unfold c₀
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem c₀_pos : 0 < c₀ := lt_of_lt_of_le (by norm_num) half_le

theorem c₀_lt_one : c₀ < 1 := by
  unfold c₀
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem sqrt_sum_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 ≤ Real.sqrt p + Real.sqrt (1 - p) ∧
      Real.sqrt p + Real.sqrt (1 - p) ≤ Real.sqrt 2 := by
  have ha := Real.sq_sqrt hp
  have hb := Real.sq_sqrt (sub_nonneg.mpr hp')
  constructor
  · nlinarith only [ha, hb, Real.sqrt_nonneg p, Real.sqrt_nonneg (1 - p),
      mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg (1 - p))]
  · nlinarith only [ha, hb, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2,
      sq_nonneg (Real.sqrt p - Real.sqrt (1 - p))]

theorem ratio_bounds (z : ℝ) : c₀ ≤ ratio z ∧ ratio z ≤ 1 := by
  obtain ⟨h, h'⟩ := sqrt_sum_bounds (q_pos z).le (q_lt_one z).le
  unfold ratio
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have he : c₀ * (1 + Real.sqrt 2) = 2 := by
    unfold c₀
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [h']) c₀_pos.le).trans_eq he,
    by linarith only [h]⟩

/-- The intensity ratio in Definition 4.2. -/
theorem w_eq (z : ℝ) : w z = 2 * Real.sqrt (q z) * Real.cosh z := by
  rw [Real.cosh_eq, ← plus_eq, ← exp_neg_a]
  have he : Real.exp (-a z) * Real.exp (a z) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ = w z * (Real.exp (-a z) * Real.exp (a z)) := by rw [he, mul_one]
    _ = _ := by ring

/-- Multiplication by the hyperbolic cosine reverses the marginal weight. -/
theorem cosh_weight (z : ℝ) :
    Real.cosh z * (2 * Real.sqrt (q z) * Real.sqrt (1 - q z)) = 1 := by
  rw [← mul_assoc, mul_comm (Real.cosh z), ← w_eq, sqrt_one_sub_q, mul_div_cancel₀ _ (w_pos z).ne']

/-- Undoing the weight in the potential pairing gives the bounded ratio. -/
theorem ratio_eq (z : ℝ) :
    ratio z = Real.cosh z * (2 * (Real.sqrt (q z) + Real.sqrt (1 - q z) - 1)) := by
  have he : (Real.sqrt (q z) + Real.sqrt (1 - q z) - 1) *
      (1 + Real.sqrt (q z) + Real.sqrt (1 - q z)) =
      2 * Real.sqrt (q z) * Real.sqrt (1 - q z) := by
    nlinarith only [Real.sq_sqrt (q_pos z).le, Real.sq_sqrt (sub_nonneg.mpr (q_lt_one z).le)]
  rw [ratio, div_eq_iff (by positivity)]
  calc
    _ = 2 * (Real.cosh z * (2 * Real.sqrt (q z) * Real.sqrt (1 - q z))) := by
      rw [cosh_weight, mul_one]
    _ = _ := by rw [← he]; ring

/-- Pairing opposite fields gives the symmetric intensity identity. -/
theorem w_add_neg (z : ℝ) : w z + w (-z) = ratio z + 2 * Real.cosh z := by
  rw [w_eq, w_eq (-z), q_neg, Real.cosh_neg, ratio_eq]
  ring

/-- The two shifts in the exponential moment, before averaging over fields. -/
theorem tilt_eq (z : ℝ) :
    w z * (Real.exp (a z) + Real.exp (-a z) - 2) =
      2 * Real.cosh z + Real.exp z - 2 * w z := by
  rw [mul_sub, mul_add, plus_eq, minus_eq, Real.cosh_eq]
  ring

end

end Papers.arxiv_2611_05981.SoftField
