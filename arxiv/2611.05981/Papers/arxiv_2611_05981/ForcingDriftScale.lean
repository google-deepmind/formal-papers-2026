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

public import Papers.arxiv_2611_05981.ConnectivityDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameters of the finite-depth recurrence in Lemma 3.3

These estimates apply at the full upper endpoint of the stated range of
forcing means. The inverse of the comparison probability rescales the
one-variable success probability to a quantity of order one near the
slowest part of the iteration.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

open scoped Topology

/-- One generation of the complete forcing tree success recurrence. -/
@[expose] def update (k : ℕ) (μ p : ℝ) := exp (-μ * (1 - p) ^ (k - 1))

/-- The logarithmic quantity used to define the comparison probability. -/
@[expose] def base (k : ℕ) := log k + log (log k)

/-- The reciprocal of the paper's comparison probability `r`. -/
@[expose] def factor (k : ℕ) := k * base k

/-- Size of the correction in the range of forcing means. -/
@[expose] def eps (k : ℕ) := log (log k) ^ 2 / log k ^ 2

/-- Largest allowed forcing mean of Lemma 3.3. -/
@[expose] def mean (k : ℕ) :=
  base k + 1 + (log (log k) + 1 / 2) / log k - 6 * eps k

/-- Elementary hypotheses on the width used in the recurrence analysis. -/
structure Large (k : ℕ) : Prop where
  hk : 2 ≤ k
  hl : 1000 ≤ log k
  hb : 10 ≤ log (log k)
  hbl : log (log k) ≤ log k / 1000
  hlk : log k ^ 2 ≤ k

theorem eventually_large : ∀ᶠ k : ℕ in atTop, Large k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ ↦ log k ^ 2 / k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  have ha := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1000,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 10,
    ha.eventually_le_const (by positivity : (0 : ℝ) < 1 / 1000),
    hs.eventually_le_const zero_lt_one] with k hk hl hb hbl hlk
  change 1000 ≤ log k at hl
  change log (log k) / log k ≤ 1 / 1000 at hbl
  have hp : 0 < log k := by linarith
  have hq : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact ⟨hk, hl, hb, by linarith only [(div_le_iff₀ hp).mp hbl], (div_le_one hq).mp hlk⟩

theorem Large.kpos (h : Large k) : 0 < (k : ℝ) := by
  exact_mod_cast (show 0 < k by have := h.hk; omega)

theorem Large.lpos (h : Large k) : 0 < log k := by linarith only [h.hl]

theorem Large.bpos (h : Large k) : 0 < log (log k) := by linarith only [h.hb]

theorem Large.factor_pos (h : Large k) : 0 < factor k :=
  mul_pos h.kpos (add_pos h.lpos h.bpos)

theorem Large.eps_pos (h : Large k) : 0 < eps k := by
  have := h.lpos
  have := h.bpos
  unfold eps
  positivity

theorem Large.mean_bounds (h : Large k) : base k + 1 ≤ mean k ∧ mean k ≤ base k + 2 := by
  have hL := h.lpos
  have hb := h.bpos
  have hc : 6 * eps k ≤ (log (log k) + 1 / 2) / log k := by
    unfold eps
    field_simp
    linarith only [hL, mul_le_mul_of_nonneg_right h.hbl hb.le, sq_nonneg (log (log k))]
  have ht : (log (log k) + 1 / 2) / log k ≤ 1 :=
    (div_le_one hL).mpr (by linarith only [h.hl, h.hbl])
  unfold mean
  constructor <;> linarith only [hc, ht, h.eps_pos]

theorem Large.mean_le (h : Large k) : mean k ≤ 2 * log k := by
  have hu := h.mean_bounds.2
  unfold base at hu
  linarith only [hu, h.hl, h.hbl]

theorem Large.mean_pos (h : Large k) : 0 < mean k :=
  lt_of_lt_of_le (add_pos (add_pos h.lpos h.bpos) zero_lt_one) h.mean_bounds.1

/-- The density bound on the full formula supplies the forcing mean bound. -/
theorem Large.mean_of_density (h : Large k) {m n : ℕ} (hn : 0 < n)
    (hd : (m : ℝ) / n ≤ repairDensity k) : (m : ℝ) * k / n / 2 ^ k ≤ mean k := by
  have := h.kpos
  rw [repairDensity, ite_eq_left h.hk] at hd
  unfold mean base eps
  field_simp at hd ⊢
  linarith only [hd]

end

end

end Papers.arxiv_2611_05981.ForcingDrift
