module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorCorrelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the low-correlation terms

After normalization by the block's tangent point, the constant and linear
terms pay for the transfer to the strong colors. The quadratic remainder is
small compared with the squared distance of the full row from uniform.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Real Finset
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ}

private lemma slope_ratio (h : Regime q t) (l : ℕ) :
    slope q t / (A l * q) ≤ 1 / 4 := by
  rw [div_le_iff₀ (mul_pos (A_pos _) h.qpos)]
  have h1 : 3200 * L q ≤ q :=
    le_trans (show 3200 * L q ≤ L q ^ 2 by nlinarith [h.big]) (h.pow_le (by decide))
  linarith [h.slope_le, mul_le_mul_of_nonneg_right (A_lower l) h.qpos.le]

private lemma remainder_ratio (h : Regime q t) (l : ℕ) :
    remainder q t / (A l * q) ≤ tau * t := by
  have ht := h.pos
  have htau := tau_pos
  have hs := slope_pos h.two ht
  have h1 : slope q t ^ 2 ≤ tau * t * A l * L q ^ 10 := by
    have h2 : 64 ≤ tau * t * A l := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (A_lower l) (by positivity : 0 ≤ tau * t))
      rw [tau]
      linarith [h.lo, h.big]
    refine (pow_le_pow_left₀ hs.le h.slope_le 2).trans ?_
    rw [mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num]
    exact mul_le_mul h2 (pow_le_pow_right₀ h.one (by decide)) (sq_nonneg _) (by linarith)
  rw [div_le_iff₀ (mul_pos (A_pos _) h.qpos), remainder]
  have he : exp (slope q t / 32) ≤ exp (L q / 4) := exp_le_exp.mpr (by linarith [h.slope_le])
  refine (mul_le_mul h1 he (exp_pos _).le ((sq_nonneg _).trans h1)).trans ?_
  rw [mul_assoc _ (L q ^ 10), mul_comm (L q ^ 10), ← mul_assoc (tau * t)]
  exact mul_le_mul_of_nonneg_left h.quarter_mul
    (mul_nonneg (mul_nonneg htau.le ht.le) (A_pos l).le)

private lemma tangent_allowance (h : Regime q t) (ν : Law q) :
    log (A #(weak ν)) - 1 + (#(weak ν) : ℝ) / q / A #(weak ν) ≤
      -(allowance #(weak ν) + 1 / 4) * (#(strong ν) / (q : ℝ)) := by
  have he : (#(strong ν) : ℝ) + #(weak ν) = q := by exact_mod_cast card_split ν
  have he' : #(strong ν) / (q : ℝ) = 1 - #(weak ν) / (q : ℝ) := by
    have hq0 := h.qpos
    field_simp
    linarith
  rw [he']
  exact pool_tangent h.toLarge _

/-- The linear bound for one pooled color, excluding large correlations. -/
@[expose] noncomputable def lowCost (ν : Law q) (a : Fin q) : Test q :=
  (log (A #(weak ν)) - 1) • W a +
    (1 / (A #(weak ν) * q)) • ∑ b ∈ low ν a, W a * W b

lemma low_cost (h : Regime q t) (hν : Balanced ν) (a : Fin q) :
    avg ν (rate q t) (lowCost ν a) ≤
      -(allowance #(weak ν)) * (#(strong ν) / (q : ℝ)) + tau * t * spread ν a := by
  simp only [lowCost, map_add, map_smul, smul_eq_mul, map_sum, W_pair h.two h.pos hν,
    W_mean h.two hν, mul_one]
  let l := #(weak ν)
  let s := #(strong ν) / (q : ℝ)
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) h.qpos.le
  have h1 := tangent_allowance h ν
  have h2 := mul_le_mul_of_nonneg_right (slope_ratio h l) hs
  have h3 := mul_le_mul_of_nonneg_right (remainder_ratio h l) (spread_bounds hν a).1
  have h4 := mul_le_mul_of_nonneg_left (low_pair_sum h hν a)
    (one_div_nonneg.mpr (mul_nonneg (A_pos l).le h.qpos.le))
  have he : 1 / (A l * q) *
      (l + slope q t * s + remainder q t * spread ν a) =
      (l : ℝ) / q / A l + slope q t / (A l * q) * s +
        remainder q t / (A l * q) * spread ν a := by
    have hq0 := h.qpos
    have ha := A_pos l
    field_simp
  rw [show (#(weak ν) : ℝ) = (l : ℝ) by rfl, he] at h4
  change log (A l) - 1 + _ ≤ -(allowance l) * s + _
  change log (A l) - 1 + (l : ℝ) / q / A l ≤ -(allowance l + 1 / 4) * s at h1
  linarith only [h1, h2, h3, h4]

end Papers.arxiv_2610_40510.ColorEntropy
