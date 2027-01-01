module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorAffinityBounds
public import Papers.arxiv_2610_40510.ColorPool
public import Papers.arxiv_2610_40510.ColorProductMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the nearly deterministic colors

For a very small second-moment deficit, keep the sharp leading coefficient
`log 2` of the mixing cost. For the rest of this block, the quartic term in
the edge bound absorbs the entire mixing cost.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Finset Real
open scoped Finset

variable {q l : ℕ} {ν : Law q} {t u : ℝ}

private lemma tiny_exp (h : Regime q t) (hu : u ≤ 1 / L q ^ 2) :
    8 * t * u ≤ 16 / L q := by
  have hl := h.toLarge.pos
  have ht := h.pos
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 8 * t)).trans ?_
  field_simp
  linarith [h.hi]

private lemma tiny_J (h : Regime q t) (hu : u ≤ 1 / L q ^ 2) :
    log 2 * q * J t u ≤ (log 2 + 100 / L q) / q := by
  have hl := h.toLarge.pos
  have hq := h.qpos
  have e : (q : ℝ) * J t u ≤ (1 + 36 / L q) / q := by
    rw [le_div_iff₀ hq, J, ← h.exp_log, ← exp_add, ← exp_add]
    refine le_trans (exp_le_exp.mpr ?_) h.exp_correction
    linarith [tiny_exp h hu, h.lo,
      show 16 / L q ≤ 18 / L q from div_le_div_of_nonneg_right (by norm_num) hl.le]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left e log_two_pos.le).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hq.le
  rw [mul_add, mul_one, ← mul_div_assoc]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith [log_two_le]) hl.le) _

private lemma tiny_K (h : Regime q t) (hu : u ≤ 1 / L q ^ 2) (l : ℕ) :
    2 * log 2 * √(l : ℝ) * K q t u ≤ allowance l * ((l : ℝ) / q) := by
  have hq := h.qpos
  have hl := h.toLarge.pos
  have e : K q t u ≤ (3 / 2) / q := by
    rw [le_div_iff₀ hq, K, ← h.exp_log, ← exp_add, h.exp_log]
    refine le_trans (exp_le_exp.mpr ?_) (h.exp_correction.trans h.correction)
    have h1 := tiny_exp h hu
    have h2 := h.ratio
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith [h.lo]
  have hj := log_two_pos
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2 * log 2 * √(l : ℝ))).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc (allowance l)]
  apply div_le_div_of_nonneg_right _ hq.le
  linarith [allowance_sqrt l, mul_le_mul_of_nonneg_right log_two_le (Real.sqrt_nonneg (l : ℝ))]

private lemma moderate_exp (h : Regime q t) (hu : u ≤ 1 / 64) :
    8 * t * u ≤ L q / 4 := by
  linarith [mul_le_mul_of_nonneg_left hu h.pos.le, h.hi]

private lemma moderate_J (h : Regime q t) (hu : u ≤ 1 / 64) :
    log 2 * q * J t u ≤ exp (-(L q / 4)) := by
  rw [mul_assoc]
  have h0 : 0 ≤ (q : ℝ) * J t u := mul_nonneg h.qpos.le (Real.exp_pos _).le
  refine (mul_le_of_le_one_left h0 log_two_le).trans ?_
  rw [J, ← h.exp_log, ← exp_add, exp_le_exp]
  linarith [moderate_exp h hu, h.lo, h.toLarge.pos]

private lemma moderate_K (h : Regime q t) (hu : u ≤ 1 / 64) (hlq : l ≤ q) :
    2 * log 2 * √(l : ℝ) * K q t u ≤ 4 * exp (-(L q / 4)) := by
  have hs : √(l : ℝ) ≤ exp (L q / 2) := by
    rw [Real.sqrt_le_iff, sq, ← exp_add, add_halves, h.exp_log]
    exact ⟨(Real.exp_pos _).le, by exact_mod_cast hlq⟩
  have he : exp (L q / 2) * K q t u ≤ 2 * exp (-(L q / 4)) := by
    have h1 := h.ratio
    have h2 : 2 / L q ≤ 18 / L q :=
      div_le_div_of_nonneg_right (by norm_num) h.toLarge.pos.le
    rw [K, ← exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((h.exp_correction.trans h.correction).trans (by norm_num : (3 : ℝ) / 2 ≤ 2)) (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith [moderate_exp h hu, h.lo]
  rw [mul_assoc]
  have h3 := mul_le_mul_of_nonneg_right hs (show 0 ≤ K q t u from (Real.exp_pos _).le)
  have h4 : 0 ≤ √(l : ℝ) * K q t u := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right log_two_le h4]

private lemma moderate_charge (h : Regime q t) (hu : 1 / L q ^ 2 ≤ u) :
    5 * exp (-(L q / 4)) ≤ t * u ^ 4 / 2 := by
  have hl := h.toLarge.pos
  have he : 10 * L q ^ 7 ≤ exp (L q / 4) := by
    refine le_trans ?_ h.exp_quarter
    rw [show L q ^ 10 = L q ^ 3 * L q ^ 7 by ring]
    exact mul_le_mul_of_nonneg_right
      ((show 10 ≤ L q by linarith [h.big]).trans (le_self_pow₀ h.one (by decide))) (by positivity)
  calc
    _ ≤ 1 / (2 * L q ^ 7) := by
      rw [exp_neg]
      field_simp
      linarith
    _ = L q * (1 / L q ^ 2) ^ 4 / 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul h.lo (pow_le_pow_left₀ (by positivity) hu _) (by positivity) h.pos.le)
      (by norm_num)

lemma strong_cost (h : Regime q t) (hν : Balanced ν) {a : Fin q} (ha : a ∈ strong ν)
    (hl : l ≤ q) :
    center ν t a - L q + log 2 * q * J t (z ν a) + 2 * log 2 * √(l : ℝ) * K q t (z ν a) ≤
      t * edge ν a + allowance l * ((l : ℝ) / q) := by
  have he := mul_le_mul_of_nonneg_left (edge_ge_theta h.two hν a) h.pos.le
  have hb := mem_strong.mp ha
  unfold center
  rcases le_total (z ν a) (1 / L q ^ 2) with hu | hu
  · linarith only [he, tiny_J h hu, tiny_K h hu l, h.gap,
      mul_nonneg h.pos.le (show 0 ≤ z ν a ^ 4 by positivity)]
  · have hp := mul_nonneg (allowance_pos l).le (div_nonneg (Nat.cast_nonneg l) h.qpos.le)
    linarith only [he, hp, moderate_J h hb, moderate_K h hb hl, moderate_charge h hu, h.gap']

end Papers.arxiv_2610_40510.ColorEntropy
