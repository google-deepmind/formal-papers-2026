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

public import Papers.arxiv_2611_05981.SoftFieldAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Converting the finite forcing rate to the gap below the critical parameter
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter

/-- The common large-width hypotheses for the finite recursion. -/
structure Width (k : ℕ) (a : ℝ) : Prop where
  big : Large a
  degree : 3 ≤ k
  scale : log (log k) = a ^ 16
  root : log (log k) ^ (1 / 16 : ℝ) = a

theorem eventual_width : ∀ᶠ k : ℕ in atTop, ∃ a, Width k a := by
  have ht : Tendsto (fun k : ℕ ↦ log (log k)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop 0),
    ((tendsto_rpow_atTop (show 0 < (1 / 16 : ℝ) by norm_num)).comp ht).eventually
      eventually_large] with k hk hl ha
  refine ⟨_, ha, hk, ?_, rfl⟩
  change log (log k) = (log (log k) ^ (1 / 16 : ℝ)) ^ 16
  rw [← rpow_mul_natCast hl]
  norm_num

variable {k : ℕ} {a : ℝ} {P : Params}

theorem Width.kpos (h : Width k a) : 0 < (k : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) h.degree)

theorem Width.lpos (h : Width k a) : 0 < log k :=
  log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 3) h.degree)

theorem Width.l_eq (h : Width k a) : log k = exp (a ^ 16) := by
  rw [← h.scale, exp_log h.lpos]

theorem Width.bound (h : Width k a) : 1000 * a ^ 16 ≤ log k :=
  h.big.exp_base.trans_eq h.l_eq.symm

theorem Width.lge (h : Width k a) : 1000 * a ≤ log k :=
  (mul_le_mul_of_nonneg_left (h.big.power (by decide)) (by norm_num)).trans h.bound

theorem Width.radius (h : Width k a) :
    (max 1 (log (log k))) ^ (3 / 4 : ℝ) = a ^ 12 := by
  have h1 := one_le_pow₀ h.big.one (n := 16)
  rw [h.scale, max_eq_right h1, ← rpow_natCast_mul h.big.pos.le,
    show (↑(16 : ℕ) : ℝ) * (3 / 4) = ↑(12 : ℕ) by norm_num, rpow_natCast]

theorem Width.penalty (h : Width k a) (hd : P.d = k - 1) :
    log k - log P.d + 1 / log k ≤ 1 / (2 * a) := by
  have hl := h.lpos
  have hp := h.big.pos
  have hd' : (P.d : ℝ) = k - 1 := by
    rw [hd, Nat.cast_sub (by have := h.degree; omega), Nat.cast_one]
  have hk := h.kpos
  have hd0 : 0 < (P.d : ℝ) := Nat.cast_pos.mpr P.degree
  have he : log k - log P.d ≤ 1 / (P.d : ℝ) := by
    rw [← log_div hk.ne' hd0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    linarith only [hd']
  have h1 := h.lge
  have h2 := log_le_sub_one_of_pos hk
  have hc : 1 / (P.d : ℝ) ≤ 1 / (4 * a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h1, h2, hd', hp])
  have hb : 1 / log k ≤ 1 / (4 * a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h1, hp])
  exact (add_le_add (he.trans hc) hb).trans_eq (by ring)

/-- The extra reciprocal log allows the small perturbation of the rate
in the tree argument. -/
structure RateRange (k : ℕ) (a : ℝ) (P : Params) : Prop where
  width : Width k a
  d : P.d = k - 1
  T : P.T = a ^ 12
  lower : log k / 2 ≤ P.rate
  upper : P.rate ≤ log k + log (log k) + gammaStar - 1 / a + 1 / log k

theorem RateRange.rate_le (h : RateRange k a P) : P.rate ≤ 2 * log k := by
  have ha := h.width.big.pos
  have hl : 1 ≤ log k := by linarith only [h.width.lge, h.width.big.one]
  have hi : 1 / log k ≤ 1 := (div_le_one h.width.lpos).mpr hl
  linarith only [h.upper, h.width.scale, h.width.bound, h.width.lge, h.width.big.one,
    gammaStar_lt_one, hi, one_div_pos.mpr ha]

theorem RateRange.gap (h : RateRange k a P) : P.gamma ≤ gammaStar - 1 / (2 * a) := by
  have ha := h.width.big.pos
  have hd : 0 < (P.d : ℝ) := Nat.cast_pos.mpr P.degree
  have hk := h.width.kpos
  have hl := h.width.lpos
  rw [Params.gamma, Params.S, log_mul hd.ne' P.pos.ne']
  rcases le_total P.rate (log k) with hr | hr
  · have hb : 2 ≤ P.rate := by linarith only [h.width.lge, h.width.big.one, h.lower]
    have hd' : (P.d : ℝ) = k - 1 := by
      rw [h.d, Nat.cast_sub (by have := h.width.degree; omega), Nat.cast_one]
    have he : (k : ℝ) ≤ P.d * P.rate := by
      have hg : 3 ≤ (k : ℝ) := by exact_mod_cast h.width.degree
      linarith only [hg, hd', mul_le_mul_of_nonneg_left hb hd.le]
    have hi := log_le_log hk he
    rw [log_mul hd.ne' P.pos.ne'] at hi
    have hc : 1 / (2 * a) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h.width.big.one])
    linarith only [hc, hr, half_le, c₀_le_gammaStar, hi]
  · have he := h.width.penalty h.d
    have hx : 1 / a = 2 * (1 / (2 * a)) := by ring
    linarith only [h.upper, log_le_log hl hr, he, hx]

end

end

end Papers.arxiv_2611_05981.SoftField
