module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorPool
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic bound for exceptional correlations

Split the total mass into two parts. Apply a tangent to the first and retain
a logarithm of the second. Weighting by one likelihood allows this logarithm
to be estimated using only the centered square and the other first moments.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Real

variable {q : ℕ} {t : ℝ}

lemma log_split (hq : (0 : ℝ) < q) (l : ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (hp : 0 < s + y) :
    log ((s + y) / q) ≤ log (A l) - 1 + s / (A l * q) + log (1 + exp 5 / q * y) := by
  have ha := A_pos l
  let v := s / (A l * q)
  have hv : 0 ≤ v := by unfold v; positivity
  have h1 : s / q ≤ A l * exp (v - 1) := by
    have h : v ≤ exp (v - 1) := by linarith [Real.add_one_le_exp (v - 1)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ha.le)
    unfold v
    field_simp
  have h2 : 1 ≤ A l * exp (v - 1) * exp 5 := by
    have h3 := mul_le_mul_of_nonneg_right (A_bounds l).1 (Real.exp_pos (v - 1)).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (Real.exp_pos 5).le)
    rw [← exp_add, ← exp_add, Real.one_le_exp_iff]
    linarith
  rw [log_le_iff_le_exp (div_pos hp hq), exp_add, exp_log (by positivity : 0 < 1 + exp 5 / q * y),
    show log (A l) - 1 + s / (A l * q) = log (A l) + (v - 1) by unfold v; ring, exp_add,
    exp_log ha, mul_add, mul_one, add_div]
  refine add_le_add h1 ?_
  exact (le_mul_of_one_le_left (div_nonneg hy hq.le) h2).trans_eq (by ring)

private lemma swap_weight {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C) :
    x * log (1 + C * y) ≤ x * log (1 + C * x) + y := by
  have h1 : 0 < 1 + C * x := by positivity
  have h2 : 0 < 1 + C * y := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h
  have h3 : x * ((1 + C * y) / (1 + C * x) - 1) ≤ y := by
    field_simp
    linarith [mul_nonneg hc (sq_nonneg x)]
  linarith [mul_le_mul_of_nonneg_left h hx]

private lemma log_self (hq : (0 : ℝ) < q) {x : ℝ} (hx : 0 < x) :
    log (1 + exp 5 / q * x) ≤ 6 + max 0 (log x - L q) := by
  let M := max 0 (log x - L q)
  have hM : 1 ≤ exp M := Real.one_le_exp_iff.mpr (le_max_left _ _)
  have h1 : x / q ≤ exp M := by
    rw [← log_le_iff_le_exp (div_pos hx hq), Real.log_div hx.ne' hq.ne']
    exact le_max_right _ _
  have h2 : 1 + exp 5 ≤ exp 6 := by
    rw [show (6 : ℝ) = 5 + 1 by norm_num, exp_add]
    linarith [mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos 5).le,
      Real.one_le_exp_iff.mpr (show (0 : ℝ) ≤ 5 by norm_num)]
  rw [log_le_iff_le_exp (by positivity), exp_add]
  calc
    _ = 1 + exp 5 * (x / q) := by ring
    _ ≤ exp M + exp 5 * exp M :=
      add_le_add hM (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    _ = (1 + exp 5) * exp M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma center_bound (ht : 0 < t) (x m y : ℝ) :
    max 0 (x - y) ≤ max 0 (m - y) + tau * t + (x - m) ^ 2 / (4 * tau * t) := by
  have htau := tau_pos
  have h1 : 0 ≤ max 0 (m - y) := le_max_left _ _
  refine max_le (by positivity) ?_
  have h2 : x - m - tau * t ≤ (x - m) ^ 2 / (4 * tau * t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (x - m - 2 * tau * t)]
  linarith [le_max_right 0 (m - y)]

lemma log_exception (h : Regime q t) (m : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * log (1 + exp 5 / q * y) ≤
      (6 + max 0 (m - L q) + tau * t) * x +
      1 / (4 * tau * t) * (x * (log x - m) ^ 2) + y := by
  rcases hx.eq_or_lt with he | he
  · simp [← he, hy]
  refine (swap_weight hx hy (div_nonneg (exp_pos _).le h.qpos.le)).trans ?_
  apply add_le_add_left
  have h1 := log_self h.qpos he
  have h2 := center_bound h.pos (log x) m (L q)
  refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hx).trans_eq ?_
  ring

end Papers.arxiv_2610_40510.ColorEntropy
