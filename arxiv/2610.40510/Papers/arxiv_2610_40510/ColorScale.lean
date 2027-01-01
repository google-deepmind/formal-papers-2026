module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters of the coloring bounds

The numerical inequalities are only needed eventually in the number of colors.
The explicit slack in the edge inequality will absorb the sharp entropy mixing
cost. The large absolute constants are chosen to simplify the estimates.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Filter Real
open scoped Topology

/-- Logarithmic scale of the number of colors. -/
@[expose] noncomputable def L (q : ℕ) : ℝ := Real.log q

/-- Growth conditions, independent of the chosen Poisson degree. -/
structure Large (q : ℕ) : Prop where
  two : 2 ≤ q
  big : (10 : ℝ) ^ 20 ≤ L q
  growth : L q ^ 40 ≤ q

/-- Conditions on the scaled degree at the upper endpoint of the Poisson bound. -/
structure Regime (q : ℕ) (t : ℝ) : Prop extends Large q where
  lo : L q ≤ t
  hi : t ≤ 2 * L q
  gap : t * H q + (log 2 + 100 / L q) / q ≤ L q

lemma eventually_large : ∀ᶠ q : ℕ in atTop, Large q := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 40 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_ge_atTop (10 ^ 20)),
    hp.eventually (gt_mem_nhds zero_lt_one)] with q hq h1 h2
  refine ⟨hq, h1, ?_⟩
  have hq0 : (0 : ℝ) < q := by positivity
  simp only [Function.comp_apply, one_mul, add_zero, div_lt_iff₀ hq0] at h2
  exact h2.le

variable {q : ℕ} {t : ℝ}

lemma Large.qpos (h : Large q) : (0 : ℝ) < q := by linarith [q_ge_two h.two]

lemma Large.pos (h : Large q) : 0 < L q := by linarith [h.big]

lemma Large.one (h : Large q) : 1 ≤ L q := by linarith [h.big]

lemma Large.pow_le (h : Large q) {n : ℕ} (hn : n ≤ 40) : L q ^ n ≤ q :=
  (pow_le_pow_right₀ h.one hn).trans h.growth

lemma Large.le_q (h : Large q) : L q ≤ q := by simpa using h.pow_le (n := 1) (by decide)

lemma Large.exp_log (h : Large q) : exp (L q) = q := Real.exp_log h.qpos

lemma Large.exp_quarter (h : Large q) : L q ^ 10 ≤ exp (L q / 4) := by
  apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) (Real.exp_pos _).le
  rw [← pow_mul, ← Real.exp_nat_mul]
  norm_num
  rw [show 4 * (L q / 4) = L q by ring, h.exp_log]
  exact h.growth

lemma Large.quarter_mul (h : Large q) : exp (L q / 4) * L q ^ 10 ≤ q := by
  refine (mul_le_mul_of_nonneg_left h.exp_quarter (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← h.exp_log, Real.exp_le_exp]
  linarith [h.pos]

lemma Regime.pos (h : Regime q t) : 0 < t := h.toLarge.pos.trans_le h.lo

lemma Regime.slope_le (h : Regime q t) : slope q t ≤ 8 * L q := by
  have ht := h.pos
  unfold slope
  linarith [mul_le_mul_of_nonneg_left (c_bounds h.two).2 ht.le, h.hi]

lemma Regime.gap' (h : Regime q t) : t * H q ≤ L q := by
  refine le_trans (le_add_of_nonneg_right ?_) h.gap
  exact div_nonneg (add_nonneg log_two_pos.le (div_nonneg (by norm_num) h.toLarge.pos.le))
    h.qpos.le

lemma Regime.ratio (h : Regime q t) : t / (q : ℝ) ≤ 2 / L q := by
  rw [div_le_div_iff₀ h.qpos h.toLarge.pos]
  linarith [mul_le_mul_of_nonneg_right h.hi h.toLarge.pos.le, h.pow_le (n := 2) (by decide)]

lemma exp_small {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
  nlinarith

lemma Large.exp_correction (h : Large q) :
    Real.exp (18 / L q) ≤ 1 + 36 / L q := by
  have hl := h.pos
  rw [show 36 / L q = 2 * (18 / L q) by ring]
  exact exp_small (by positivity) (by rw [div_le_iff₀ hl]; linarith [h.big])

lemma Large.correction (h : Large q) : 1 + 36 / L q ≤ 3 / 2 := by
  have h1 : 36 / L q ≤ 1 / 2 := by rw [div_le_iff₀ h.pos]; linarith [h.big]
  linarith

end Papers.arxiv_2610_40510.ColorEntropy
