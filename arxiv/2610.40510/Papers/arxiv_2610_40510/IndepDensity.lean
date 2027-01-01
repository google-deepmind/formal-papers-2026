module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepOverlap
import Papers.arxiv_2610_40510.ColorScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choice of independent-set density

The vanishing slack in the target density allows for the logarithmic error
in the overlap bound. The estimates hold also at smaller positive densities,
so replacing the target size by its floor is harmless.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Real Filter
open scoped Topology

/-- The logarithmic scale for the second-moment estimate. -/
@[expose] noncomputable def scale (d : ℕ) : ℝ := log d - log (log d) - log 2

/-- Target density in the configuration model. -/
@[expose] noncomputable def density (d : ℕ) : ℝ :=
  2 * (scale d + 1 - 1000 / log d) / d

/-- A density for which the mutual information dominates the edge gain. -/
structure Suitable (d : ℕ) (x : ℝ) : Prop extends Sparse x (scale d) where
  bound : (d : ℝ) / 2 * x ≤ (1 - x) ^ 4 * gain (IndepMoment.scale d)

lemma density_limit :
    Tendsto (fun d : ℕ => d * density d -
      (2 * log d - 2 * log (log d) + 2 - 2 * log 2)) atTop (𝓝 0) := by
  have hl : Tendsto (fun d : ℕ => log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (tendsto_const_nhds (x := (-2000 : ℝ)) |>.div_atTop hl).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [density, mul_div_cancel₀ _ hd', scale]
  ring

variable {d : ℕ} {x : ℝ}

private lemma scale_bounds (h : ColorEntropy.Large d) :
    log d / 2 ≤ scale d ∧ scale d + 1 ≤ log d := by
  have hb : (10 : ℝ) ^ 20 ≤ log d := h.big
  have hl : 0 < log d := h.pos
  have he : 2 * √(log d) + 1 ≤ log d / 2 := by
    nlinarith [Real.sq_sqrt hl.le]
  have h1 : 1 ≤ log (log d) :=
    (Real.le_log_iff_exp_le hl).mpr (by linarith [Real.exp_one_lt_three])
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  unfold scale
  constructor <;> linarith [log_le_twice_sqrt hl, ColorEntropy.log_two_pos]

private lemma tiny_density (h : ColorEntropy.Large d) :
    0 < density d ∧ density d ≤ 2 * log d / d ∧ density d ≤ 2 / log d ^ 2 := by
  have hd := h.qpos
  have hl : 0 < log d := h.pos
  have hb : (10 : ℝ) ^ 20 ≤ log d := h.big
  have h1 : 1000 / log d ≤ 1 := (div_le_one hl).mpr (by linarith)
  have h2 : 0 ≤ 1000 / log d := by positivity
  have h3 := scale_bounds h
  have h4 : density d ≤ 2 * log d / d := by
    rw [density]
    exact div_le_div_of_nonneg_right (by linarith [h3.2]) hd.le
  refine ⟨div_pos (by linarith [h3.1]) hd, h4, h4.trans ?_⟩
  rw [div_le_div_iff₀ hd (by positivity)]
  linarith [show log (d : ℝ) ^ 3 ≤ d from h.pow_le (by decide)]

private lemma sparse_of_le (h : ColorEntropy.Large d) (hx : 0 < x) (hxd : x ≤ density d) :
    Sparse x (scale d) := by
  have hd := h.qpos
  have hl : 0 < log d := h.pos
  have hb : (10 : ℝ) ^ 20 ≤ log d := h.big
  obtain ⟨h1, h2⟩ := scale_bounds h
  have hs : 4096 ≤ scale d := by linarith
  have hs0 : 0 < scale d := by linarith
  have hx' : x ≤ 2 / log d ^ 2 := hxd.trans (tiny_density h).2.2
  have hm : x ≤ 1 / (8 * scale d) := by
    refine hx'.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hhalf : x < 1 / 2 := hm.trans_lt (one_div_lt_one_div_of_lt
    (by norm_num) (by linarith))
  refine ⟨hx, hhalf, hs, hm, ?_⟩
  have h3 := Real.log_le_log hx (hxd.trans (tiny_density h).2.1)
  rw [log_div (by positivity) hd.ne', log_mul (by norm_num) hl.ne'] at h3
  unfold scale
  linarith

private lemma suitable_of_le (h : ColorEntropy.Large d) (hx : 0 < x) (hxd : x ≤ density d) :
    Suitable d x := by
  have hs := sparse_of_le h hx hxd
  have hd := h.qpos
  have hl : 0 < log d := h.pos
  have h1 : (d : ℝ) / 2 * x ≤ scale d + 1 - 1000 / log d := by
    rw [density, le_div_iff₀ hd] at hxd
    linarith
  have h2 : 128 / scale d ≤ 256 / log d := by
    rw [div_le_div_iff₀ hs.spos hl]
    linarith [(scale_bounds h).1]
  have h3 : 4 * x * gain (scale d) ≤ 8 / log d := by
    have h4 := (gain_upper hs.spos).trans (scale_bounds h).2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hxd.trans (tiny_density h).2.2)
      (by norm_num : (0 : ℝ) ≤ 4)) h4 hs.gain_pos.le (by positivity)).trans_eq ?_
    field_simp
    ring
  have h5 : 1 - 4 * x ≤ (1 - x) ^ 4 := by
    linarith [mul_nonneg (sq_nonneg x) (add_nonneg (sq_nonneg (x - 2)) zero_le_two)]
  refine ⟨hs, le_trans ?_ (mul_le_mul_of_nonneg_right h5 hs.gain_pos.le)⟩
  have h6 : 0 ≤ 1 / log d := by positivity
  unfold gain at h3 ⊢
  simp only [div_eq_mul_inv] at h1 h2 h3 h6 ⊢
  linarith only [h1, h2, h3, h6]

lemma eventually_suitable : ∀ᶠ d : ℕ in atTop, 3 ≤ d ∧ 0 < density d ∧ density d < 1 / 2 ∧
    ∀ x : ℝ, 0 < x → x ≤ density d → Suitable d x := by
  filter_upwards [ColorEntropy.eventually_large, eventually_ge_atTop 3] with d h hd
  have hp := (tiny_density h).1
  exact ⟨hd, hp, (sparse_of_le h hp le_rfl).half, fun _ => suitable_of_le h⟩

lemma info_dominates (h : Suitable d x) {y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (d : ℝ) / 2 * ((y - x ^ 2) ^ 2 / (1 - x) ^ 4) ≤ info x y := by
  have h1 := info_quadratic h.toSparse hy hyx
  have hx := h.pos
  have hx1 : 0 < 1 - x := by linarith [h.half]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hx
  linarith only [mul_le_mul_of_nonneg_right h.bound (sq_nonneg (y - x ^ 2)),
    mul_le_mul_of_nonneg_left h1 (pow_pos hx1 4).le]

end Papers.arxiv_2610_40510.IndepMoment
