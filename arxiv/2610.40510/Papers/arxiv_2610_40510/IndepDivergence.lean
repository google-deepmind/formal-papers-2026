module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorEntropySplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutual information of the two independent-set indicators

At common density `x` and overlap `y`, the four probabilities are
`1 - 2x + y`, `x - y`, `x - y` and `y`. We need bounds uniform even at
the ends of the overlap interval. Each summand of the relative entropy
in its nonnegative form controls a squared difference of square roots.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Real ColorEntropy

/-- One coordinate of the relative entropy with the linear term subtracted. -/
@[expose] noncomputable def loss (p q : ℝ) : ℝ := ent p - p * log q - p + q

lemma loss_sqrt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (√p - √q) ^ 2 ≤ loss p q := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he, loss, ent_zero, Real.sq_sqrt hq.le]
  have hp' := Real.sqrt_pos.mpr hp
  have hq' := Real.sqrt_pos.mpr hq
  have hl := log_le_sub_one_of_pos (div_pos hq' hp')
  rw [log_div hq'.ne' hp'.ne', log_sqrt hq.le, log_sqrt hp.le] at hl
  have h1 := mul_le_mul_of_nonneg_left hl hp'.le
  rw [mul_sub (√p) (√q / √p), mul_div_cancel₀ _ hp'.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hp'.le
  rw [← mul_assoc, Real.mul_self_sqrt hp.le] at h2
  rw [loss, ent, sub_sq, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  linarith [Real.sq_sqrt hp.le]

lemma loss_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ loss p q :=
  (sq_nonneg _).trans (loss_sqrt hp hq)

/-- Mutual information of two Boolean variables with common mean `x`
and joint probability `y` of both being true. -/
@[expose] noncomputable def info (x y : ℝ) : ℝ :=
  ent (1 - 2 * x + y) + 2 * ent (x - y) + ent y - 2 * (ent x + ent (1 - x))

variable {x y u : ℝ}

lemma info_loss (hx : 0 < x) (hx2 : x < 1 / 2) (y : ℝ) :
    info x y = loss (1 - 2 * x + y) ((1 - x) ^ 2) +
      2 * loss (x - y) (x * (1 - x)) + loss y (x ^ 2) := by
  have h : 0 < 1 - x := by linarith
  simp only [info, loss, ent, log_pow, log_mul hx.ne' h.ne']
  push_cast
  ring

lemma info_sqrt (hx : 0 < x) (hx2 : x < 1 / 2) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (√y - x) ^ 2 ≤ info x y := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 ≤ 1 - 2 * x + y := by linarith
  have h3 := loss_nonneg h2 (pow_pos h1 2)
  have h4 := loss_nonneg (sub_nonneg.mpr hyx) (mul_pos hx h1)
  have h5 := loss_sqrt hy (pow_pos hx 2)
  rw [Real.sqrt_sq hx.le] at h5
  rw [info_loss hx hx2]
  linarith

/-- Keep the logarithmic gain from the joint success, and the entropy of
the remaining fraction of each set. -/
lemma info_overlap (hx : 0 < x) (hx2 : x < 1 / 2) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    x * (u * (-log x + 1) + ent u + 2 * ent (1 - u) - x) ≤ info x (x * u) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 ≤ 1 - 2 * x + x * u := by linarith [mul_nonneg hx.le hu]
  have h3 := loss_nonneg h2 (pow_pos h1 2)
  have h4 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hx.le (sub_nonneg.mpr hu1)) (Real.log_nonpos h1.le (by linarith))
  rw [loss, log_pow] at h3
  rw [info, show x - x * u = x * (1 - u) by ring, ent_mul, ent_mul]
  unfold ent at *
  push_cast at h3
  linarith only [h3, h4]

end Papers.arxiv_2610_40510.IndepMoment
