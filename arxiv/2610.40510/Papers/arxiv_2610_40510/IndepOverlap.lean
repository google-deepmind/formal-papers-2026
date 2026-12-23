module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepDivergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform lower bound for the overlap cost

Write the common density as `x` and the fraction of one set in the other
as `u`. Very small overlaps are controlled by a square-root bound. For
intermediate overlaps we can afford to lose half the logarithmic term.
Near complete overlap we retain the full logarithmic term and bound the
binary entropy error by a geometric mean.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Real ColorEntropy

/-- Conditions on the density and a lower estimate for its negative logarithm. -/
structure Sparse (x s : ℝ) : Prop where
  pos : 0 < x
  half : x < 1 / 2
  big : 4096 ≤ s
  small : x ≤ 1 / (8 * s)
  scale : s ≤ -log x

/-- Coefficient in the quadratic lower bound for the mutual information. -/
@[expose] noncomputable def gain (s : ℝ) : ℝ := s + 1 - 128 / s

variable {x s y u : ℝ}

lemma Sparse.spos (h : Sparse x s) : 0 < s := by linarith [h.big]

lemma Sparse.gain_pos (h : Sparse x s) : 0 < gain s := by
  have h1 : 128 / s < 1 := (div_lt_one h.spos).mpr (by linarith [h.big])
  unfold gain; linarith [h.spos]

lemma gain_upper (hs : 0 < s) : gain s ≤ s + 1 :=
  sub_le_self _ (by positivity)

lemma log_le_twice_sqrt {v : ℝ} (hv : 0 < v) : log v ≤ 2 * √v := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hv)
  rw [log_sqrt hv.le] at h
  linarith

private lemma small_overlap (h : Sparse x s) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hb : y ≤ x * (1 / (8 * s))) :
    gain s * (y - x ^ 2) ^ 2 ≤ x * info x y := by
  have hx := h.pos
  have hs := h.spos
  have hi := info_sqrt hx h.half hy hyx
  have hi0 := (sq_nonneg _).trans hi
  have h1 : (√y + x) ^ 2 ≤ 4 * (x * (1 / (8 * s))) := by
    nlinarith [Real.sq_sqrt hy, sq_nonneg (√y - x), mul_le_mul_of_nonneg_left h.small hx.le]
  have h2 : (y - x ^ 2) ^ 2 ≤ info x y * (4 * (x * (1 / (8 * s)))) := by
    rw [show y - x ^ 2 = (√y - x) * (√y + x) by nlinarith [Real.sq_sqrt hy], mul_pow]
    exact mul_le_mul hi h1 (sq_nonneg _) hi0
  have h3 : gain s ≤ 2 * s := by linarith [gain_upper hs, h.big]
  refine (mul_le_mul h3 h2 (sq_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

private lemma log_fraction (hs : 4096 ≤ s) (hu : 1 / (8 * s) ≤ u) :
    -(s / 2) ≤ log u := by
  have hs0 : 0 < s := by linarith
  have he : 2 * √(8 * s) ≤ s / 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 8 * s by positivity)]
  have h1 := log_le_log (by positivity) hu
  rw [one_div, Real.log_inv] at h1
  linarith [log_le_twice_sqrt (show 0 < 8 * s by positivity)]

private lemma middle_overlap (h : Sparse x s) (hu : 1 / (8 * s) ≤ u) (hu1 : u ≤ 1 / 4) :
    gain s * u ^ 2 ≤ u * (-log x + 1) + ent u + 2 * ent (1 - u) - x := by
  have hx := h.small.trans hu
  have hu0 := h.pos.le.trans hx
  have h1 : ent u ≥ u * -(s / 2) := mul_le_mul_of_nonneg_left (log_fraction h.big hu) hu0
  have h2 : -u ≤ ent (1 - u) := by
    unfold ent
    linarith [Real.self_sub_one_le_mul_log (by linarith : 0 ≤ 1 - u)]
  have h3 : u ^ 2 ≤ u / 4 := by nlinarith
  have h4 := mul_le_mul (gain_upper h.spos) h3 (sq_nonneg _) (by linarith [h.big])
  linarith [mul_le_mul_of_nonneg_left h.scale hu0,
    mul_le_mul_of_nonneg_left h.big hu0]

private lemma binary_loss (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    -(4 * √(u * (1 - u))) ≤ ent u + 2 * ent (1 - u) := by
  have hv := sub_nonneg.mpr hu1
  have h1 := binary_entropy hu hv
  rw [add_sub_cancel, show ent 1 = 0 by simp [ent]] at h1
  have h2 : ent u ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hu (Real.log_nonpos hu hu1)
  have h3 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [Real.sqrt_mul hu]
  linarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg (sqrt_nonneg u) (sqrt_nonneg (1 - u)))]

private lemma large_overlap (h : Sparse x s) (hu : 1 / 4 ≤ u) (hu1 : u ≤ 1) :
    gain s * u ^ 2 ≤ u * (-log x + 1) + ent u + 2 * ent (1 - u) - x := by
  have hu0 : 0 ≤ u := by linarith
  have hs := h.spos
  have hv := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  have h1 : 4 * √(u * (1 - u)) ≤ s * (u * (1 - u)) + 4 / s := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hs]
    have h2 := sq_nonneg (s * √(u * (1 - u)) - 2)
    rw [sub_sq, mul_pow, Real.sq_sqrt hv] at h2
    linarith
  have h3 : 8 / s ≤ 128 / s * u ^ 2 := by field_simp; nlinarith
  have h4 : x ≤ 1 / s := h.small.trans (one_div_le_one_div_of_le hs (by linarith))
  rw [gain]
  have hm := binary_loss hu0 hu1
  have h5 := mul_le_mul_of_nonneg_left h.scale hu0
  have h6 : 0 ≤ 1 / s := by positivity
  simp only [div_eq_mul_inv] at h1 h3 h4 h6 ⊢
  linarith only [h1, h3, h4, hm, h5, h6, hv]

lemma info_quadratic (h : Sparse x s) (hy : 0 ≤ y) (hyx : y ≤ x) :
    gain s * (y - x ^ 2) ^ 2 ≤ x * info x y := by
  let u := y / x
  have he : y = x * u := (mul_div_cancel₀ y h.pos.ne').symm
  have hu : 0 ≤ u := div_nonneg hy h.pos.le
  have hu1 : u ≤ 1 := (div_le_one h.pos).mpr hyx
  rcases le_total u (1 / (8 * s)) with hb | hb
  · exact small_overlap h hy hyx (he.le.trans (mul_le_mul_of_nonneg_left hb h.pos.le))
  have hx := h.small.trans hb
  have h1 : gain s * (u - x) ^ 2 ≤ u * (-log x + 1) + ent u + 2 * ent (1 - u) - x := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hx) (sub_le_self u h.pos.le) 2) h.gain_pos.le).trans ?_
    rcases le_total u (1 / 4) with hmid | hmid
    · exact middle_overlap h hb hmid
    exact large_overlap h hmid hu1
  have h2 := (mul_le_mul_of_nonneg_left h1 h.pos.le).trans (info_overlap h.pos h.half hu hu1)
  rw [he]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h2 h.pos.le)

end Papers.arxiv_2610_40510.IndepMoment
